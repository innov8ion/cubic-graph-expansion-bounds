#!/usr/bin/env bash
# Browser first. Only on the owner's explicit request after both hosted preflights.
# Keep the mutating route inside the existing guarded entry point.
set -euo pipefail
umask 077
cd "$(dirname "$0")/.."
exec python3 -IB - "$@" 3<&0 <<'PY'
import argparse
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import signal
import subprocess
import sys
import tempfile

card = runpy.run_path("scripts/submission_card.py")
monitor = runpy.run_path("scripts/palomar-monitor.py")
require = card["require"]
Hold = card["Hold"]
root = Path.cwd()
token_file = root / ".palomar" / "token"
attempt_file = token_file.with_name("intake-pending")
interrupted = False


def stop_after_call(signum, frame):
    # Let a bounded call return. Preserve its reply even when stopping.
    global interrupted
    interrupted = True


def checkpoint(marker, **fields):
    marker.write(json.dumps(fields) + "\n")
    marker.flush()
    os.fsync(marker.fileno())


def submission_id(data, field, pending):
    # Only keep bounded identifiers, never credentials or arbitrary reply text.
    sid = data.get(field)
    if (isinstance(sid, str) and re.fullmatch(r"[a-z0-9]{12}|[a-f0-9]{13,32}", sid)
            and sid not in (pending, data.get("access_token"), data.get("pending_secret"))):
        return sid
    return None


def save_receipt(sid, token):
    # Publish a complete owner-only file without overwriting a racing receipt.
    folder = token_file.parent
    require(not folder.is_symlink(), "Check receipt storage")
    with tempfile.NamedTemporaryFile(mode="w", dir=folder, prefix=".token.", suffix=".new") as fresh:
        json.dump({"access_token": token, "submission_id": sid}, fresh)
        fresh.write("\n")
        fresh.flush()
        os.fsync(fresh.fileno())
        os.link(fresh.name, token_file)


def refusal(code, body, delay, marker, pending):
    # Only emit fixed labels, counts and canonical identifiers. Never echo
    # a free-form message, individual file diagnostic, header or token.
    fields = [f"HTTP {code}", {400: "check submission inputs", 409: "check existing submission",
             429: "rate limited", 503: "service unavailable"}.get(code, "intake stopped")]
    try:
        data = json.loads(body, object_pairs_hook=card["unique_keys"])
    except (ValueError, Hold, RecursionError):
        data = {}
    if not isinstance(data, dict):
        data = {}
    if code in (429, 503) and re.fullmatch(rb"[0-9]{1,8}", delay):
        fields.append(f"retry_after_seconds={int(delay)}")
    if code == 400 and isinstance(data.get("problems"), list):
        fields.append(f"problem_count={len(data['problems'])}")
    if code == 409:
        sid = submission_id(data, "existing_submission_id", pending)
        if sid:
            checkpoint(marker, existing_submission_id=sid)
            fields.append(f"existing_submission_id={sid}")
    consumed = data.get("proof_consumed")
    if type(consumed) is bool or consumed == "unknown":
        fields.append("proof_consumed=" + str(consumed).lower())
    print(" | ".join(fields), file=sys.stderr)


def request(endpoint, payload, marker):
    # Nothing sensitive in argv, stderr, shell traces or redirected requests.
    require(not interrupted, "Interrupted")
    result = subprocess.run(
        ["curl", "-q", "--silent", "--fail-with-body", "--max-time", "90",
         "--max-filesize", "1048576", "--write-out", "\n%{http_code}\n%header{retry-after}",
         "-H", "Content-Type: application/json", "--data-binary", "@-",
         "https://submit.palomar-registry.org/api/" + endpoint],
        input=json.dumps(payload).encode(), capture_output=True, timeout=95, start_new_session=True,
    )
    require(result.returncode in (0, 22), "Incomplete transport")
    body, code, delay = result.stdout.rsplit(b"\n", 2)
    require(re.fullmatch(rb"[1-5][0-9]{2}", code), "Unexpected intake status")
    if not code.startswith(b"2"):
        refusal(int(code), body, delay, marker, payload.get("pending_secret"))
        raise Hold("Intake refused")
    require(result.returncode == 0, "Incomplete intake")
    return json.loads(body, object_pairs_hook=card["unique_keys"])


def github(method, path, payload=None):
    cmd = ["gh", "api", "--hostname", "github.com", "-X", method, path]
    if payload is not None:
        cmd += ["--input", "-"]
    if method == "POST":
        require(not interrupted, "Interrupted")
    return subprocess.run(cmd, input=json.dumps(payload).encode() if payload else b"",
                          timeout=90, capture_output=True, check=True, start_new_session=True,
                          env=dict(os.environ, GH_PROMPT_DISABLED="1")).stdout


def matches_gist(data, gid, challenge):
    files = data.get("files")
    return (data.get("id") == gid and data.get("public") is False
            and isinstance(files, dict) and set(files) == {"palomar.txt"}
            and files["palomar.txt"].get("content") == challenge
            and files["palomar.txt"].get("truncated", False) is False)


def submit(payload, marker):
    repo = payload["repository"]
    cleanup = []
    try:
        intake = request("submit", payload, marker)
        challenge = intake["challenge"]
        pending = intake["pending_secret"]
        require(isinstance(pending, str) and pending and challenge != pending
                and re.fullmatch(r"[A-Za-z0-9_-]{1,256}", challenge),
                "Invalid intake reply")
        tag = "tags/palomar-verify-" + challenge
        require(not interrupted, "Interrupted")
        checkpoint(marker, phase="tag_started", possible_tag=tag)
        created = json.loads(github("POST", f"repos/{repo}/git/refs",
                                    {"ref": "refs/" + tag, "sha": payload["commit"]}),
                             object_pairs_hook=card["unique_keys"])
        require(created["ref"] == "refs/" + tag and created["object"]["sha"] == payload["commit"],
                "Tag creation not confirmed")
        cleanup.append(("tag", f"repos/{repo}/git/refs/{tag}"))
        checkpoint(marker, tag_created=True)
        require(not interrupted, "Interrupted")
        checkpoint(marker, phase="gist_started", possible_gist="palomar.txt")
        gist = json.loads(github("POST", "gists", {
            "public": False, "files": {"palomar.txt": {"content": challenge}},
        }), object_pairs_hook=card["unique_keys"])
        gid = gist["id"]
        require(gid != pending and re.fullmatch("[a-f0-9]{1,64}", gid), "Invalid gist reply")
        checkpoint(marker, gist_id=gid)
        require(matches_gist(gist, gid, challenge), "Gist creation not confirmed")
        cleanup.append(("gist", "gists/" + gid))
        require(not interrupted, "Interrupted")
        checkpoint(marker, phase="verify_started")
        result = request("verify", {"pending_secret": pending, "gist_id": gid}, marker)
        sid = submission_id(result, "submission_id", pending)
        require(sid, "Unexpected verification ID")
        checkpoint(marker, phase="verify_replied", submission_id=sid)
        token = result.get("access_token")
        require(isinstance(token, str) and token != pending
                and re.fullmatch(r"[A-Za-z0-9._~+/=-]{16,}", token), "Invalid verification reply")
        save_receipt(sid, token)
        checkpoint(marker, phase="receipt_saved")
        print("Submission received. Keep the private receipt local. Use the read-only monitor.")
    finally:
        incomplete = False
        for label, path in cleanup:
            try:
                if label == "tag":
                    current = json.loads(github("GET", f"repos/{repo}/git/ref/{tag}"),
                                         object_pairs_hook=card["unique_keys"])
                    require(current["ref"] == "refs/" + tag and current["object"]["sha"] == payload["commit"],
                            "Ref changed during verification")
                else:
                    current = json.loads(github("GET", path), object_pairs_hook=card["unique_keys"])
                    require(matches_gist(current, gid, challenge), "Gist changed during verification")
                github("DELETE", path)
                checkpoint(marker, cleaned=label)
            except (Exception, KeyboardInterrupt):
                # A missing, changed or ambiguously created ref is never ours to delete by guess.
                incomplete = True
                print(f"Check {label} cleanup using the private .palomar/intake-pending file.", file=sys.stderr)
        require(not incomplete and not interrupted, "Reconcile before proceeding")


def main():
    parser = argparse.ArgumentParser(description="Owner-authorized fallback only. Prefer browser sign-in.")
    parser.add_argument("repository")
    parser.add_argument("commit")
    parser.add_argument("relationship", choices=tuple(card["RELATIONSHIPS"]))
    parser.add_argument("target", help="new or the confirmed PALOMAR-YYYY-MM-DD-NNNNNN")
    args = parser.parse_args()
    require(args.target == "new" or monitor["PALOMAR_ID_RE"].fullmatch(args.target), "Check target")
    require(os.isatty(3), "Interactive owner confirmation required")
    require(shutil.which("gh") and shutil.which("curl"), "Missing gh or curl")
    record = card["prepare"](args.repository, args.commit)
    require(not token_file.parent.is_symlink() and not token_file.is_symlink()
            and not token_file.exists() and not attempt_file.is_symlink() and not attempt_file.exists()
            and all(monitor["git_ignores"](root, ".palomar/" + p.name) is True
                    for p in (token_file, attempt_file, token_file.with_name(".token.check.new"))),
            "Resolve private receipt storage or a previous submission first")
    payload = {k: record["reference"][k] for k in ("repository", "commit", "comparator_config_path")}
    payload["authorization_relationship"] = args.relationship
    if args.target != "new":
        payload["existing_id"] = args.target
    print("Owner fallback. Browser sign-in is preferred. A temporary public tag and secret gist are required.")
    print(json.dumps(payload, indent=2))
    print("Target:", args.target)
    print("Identity lookup:", record["Palomar"]["identity_lookup"])
    print("Permanent relationship:", card["RELATIONSHIPS"][args.relationship])
    if args.target == "new":
        print("Confirm the lookup found no entry. Cancel if the identity is uncertain.")
    else:
        print("Confirm the lookup matched this entry and the commit needs a new version.")
    print("Confirm owner authorization, green CI, mechanical pass with this relationship")
    print("and render success on this commit. Type the relationship code, a space and the exact target.")
    print("Press Enter alone to cancel:", flush=True)
    with os.fdopen(3) as terminal:
        if terminal.readline().rstrip("\r\n") != f"{args.relationship} {args.target}":
            print("Cancelled before intake.")
            return
    # Serialize attempts in this checkout. A lost reply leaves an explicit hold.
    token_file.parent.mkdir(mode=0o700, exist_ok=True)
    folder = token_file.parent.stat()
    require(not token_file.parent.is_symlink() and folder.st_uid == os.getuid()
            and not folder.st_mode & 0o077, "Use an owner-only private storage directory")
    for sig in (signal.SIGINT, signal.SIGHUP, signal.SIGTERM):
        signal.signal(sig, stop_after_call)
    try:
        with attempt_file.open("x") as marker:
            checkpoint(marker, phase="submit_started", repository=args.repository, commit=args.commit,
                       comparator_config_path=payload["comparator_config_path"],
                       target=args.target, relationship=args.relationship)
            require(not token_file.is_symlink() and not token_file.exists(), "Previous receipt")
            submit(payload, marker)
        require(not interrupted, "Interrupted")
        attempt_file.unlink()
    except (Exception, KeyboardInterrupt):
        sys.exit("Do not resubmit. Keep .palomar/intake-pending private. Reconcile the receipt, tag and gist. "
                 "If verification may have started without a saved link, the owner can sign in at "
                 "https://submit.palomar-registry.org/submissions (Find my submissions) while in progress. "
                 "Match the repository and commit. Keep the hold until the owner resolves it.")


try:
    main()
except Hold as exc:
    sys.exit(f"Hold: {exc}")
except (OSError, subprocess.SubprocessError, KeyError, TypeError, ValueError, AttributeError):
    sys.exit("Hold: check the local submission card and private receipt storage.")
PY
