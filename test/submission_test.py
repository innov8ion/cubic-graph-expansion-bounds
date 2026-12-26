"""No credentials, network, proof execution or hosted jobs. Only synthetic repositories."""
import hashlib
import json
import os
from pathlib import Path
import pty
import shutil
import subprocess
import sys
import tempfile
import termios
import textwrap
import unittest

ROOT = Path(__file__).resolve().parents[1]
WORKFLOW = (ROOT / ".github/workflows/palomar-preflight.yml").read_text()
REPO = "Example/fixture"
ENTRY = "PALOMAR-2026-01-01-000123"
REL = {"maintainer": "I am a responsible author or maintainer",
       "approved": "I have approval from a responsible author or maintainer"}
THEOREMS = ["Example.result" + str(n) for n in range(6)]
PRIVATE = "synthetic-private-only"
SID = "1234abcdef56"

# The child's PATH contains no real curl or gh. Unexpected calls are errors.
FAKE = r'''#!/usr/bin/env python3
import json, os, signal, sys, time
from pathlib import Path
cmd = Path(sys.argv[0]).name
args = sys.argv[1:]
assert "private-only" not in str(args)
with open("calls", "a") as f:
    f.write(json.dumps([cmd, *args]) + "\n")
marker = Path(".palomar/intake-pending").read_text()
assert "private-only" not in marker

def interrupt(phase):
    if os.environ.get("INTERRUPT") == phase:
        # Only the isolated test process group, never the invoking terminal's group.
        parent = os.getppid()
        if parent <= 1 or os.getpgid(parent) != parent:
            sys.exit(97)
        if os.getsid(0) != os.getpid():
            sys.exit(98)
        os.killpg(parent, getattr(signal, os.environ.get("GROUP_SIGNAL", "SIGINT")))
        time.sleep(.04)
        Path("survived").write_text(phase)

def gist_reply(changed=False):
    return dict(id="abcdef123", public=False,
                files={"palomar.txt":{"content":"other" if changed else "fixture123"}})

if cmd == "curl":
    assert args[:1] == ["-q"] and "@-" in args and "-L" not in args
    assert "--fail-with-body" in args and args[args.index("--write-out")+1] == "\n%{http_code}\n%header{retry-after}"
    body = json.load(sys.stdin)
    phase = args[-1].split("/")[-1]
    assert phase + "_started" in marker
    interrupt(phase)
    if os.environ.get("REJECT") and args[-1].endswith("/" + os.environ.get("AT", "submit")):
        print(os.environ["BODY"])
        print(os.environ["REJECT"])
        print(os.environ.get("DELAY",""), end="")
        sys.exit(22)
    if args[-1] == "https://submit.palomar-registry.org/api/submit":
        Path("sent").write_text(json.dumps(body))
        if os.environ.get("LOST_SUBMIT"):
            sys.exit(28)
        print('{"pending_secret":"pending-private-only","challenge":"fixture123"}')
    else:
        assert args[-1] == "https://submit.palomar-registry.org/api/verify"
        assert body == {"gist_id":"abcdef123","pending_secret":"pending-private-only"}
        if os.environ.get("FAIL_VERIFY"):
            print("synthetic-private-only", file=sys.stderr)
            sys.exit(22)
        if os.environ.get("BLOCK_RECEIPT"):
            Path(".palomar/token").write_text("other receipt")
        print(os.environ.get("REPLY", '{"access_token":"synthetic-private-only","submission_id":"1234abcdef56"}'))
    print("200")
elif cmd == "gh":
    assert args[:4] == ["api","--hostname","github.com","-X"]
    ref = "refs/tags/palomar-verify-fixture123"
    sha = json.loads(Path("sent").read_text())["commit"]
    if args[4] == "POST":
        data = json.load(sys.stdin)
        if args[5] == "gists":
            assert data == {"public":False,"files":{"palomar.txt":{"content":"fixture123"}}}
            assert "possible_gist" in marker
            interrupt("gist")
            if os.environ.get("SIGNAL"):
                os.kill(os.getppid(), getattr(signal, os.environ["SIGNAL"]))
            if os.environ.get("LOST_GIST"):
                sys.exit(1)
            print(json.dumps(gist_reply(bool(os.environ.get("BAD_GIST")))))
        else:
            assert args[5] == "repos/Example/fixture/git/refs"
            assert data["ref"] == "refs/tags/palomar-verify-fixture123"
            assert data["sha"] == json.loads(Path("sent").read_text())["commit"]
            assert "tags/palomar-verify-fixture123" in marker
            interrupt("tag")
            if os.environ.get("LOST_TAG"):
                sys.exit(1)
            print(json.dumps(dict(ref=ref,object=dict(sha=sha))))
    elif args[4] == "GET":
        if args[5] == "gists/abcdef123":
            print(json.dumps(gist_reply(bool(os.environ.get("EDITED_GIST")))))
            sys.exit(0)
        assert args[5] == "repos/Example/fixture/git/ref/tags/palomar-verify-fixture123"
        print(json.dumps(dict(ref=ref,object=dict(sha="0"*40 if os.environ.get("MOVED") else sha))))
    else:
        assert args[4] == "DELETE" and args[5] in (
            "repos/Example/fixture/git/refs/tags/palomar-verify-fixture123","gists/abcdef123")
        interrupt("tag_cleanup" if args[5].startswith("repos/") else "gist_cleanup")
        if args[5].startswith("repos/"):
            if os.environ.get("FAIL_TAG_DELETE"):
                sys.exit(1)
            if os.environ.get("CTRL_C"):
                os.kill(os.getppid(), signal.SIGINT)
else:
    sys.exit(99)
'''


class Submission(unittest.TestCase):
    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        tools = self.root / "tools"
        tools.mkdir()
        # System Ruby on macOS queries uname during startup.
        for name in ("python3", "git", "ruby", "dirname", "uname"):
            (tools / name).symlink_to(sys.executable if name == "python3" else shutil.which(name))
        for name in ("gh", "curl"):
            (tools / name).write_text(FAKE)
            (tools / name).chmod(0o700)
        self.env = dict(PATH=str(tools), HOME=str(self.root), GIT_CONFIG_GLOBAL=os.devnull,
                        GIT_CONFIG_NOSYSTEM="1", GIT_ALLOW_PROTOCOL="", GIT_TERMINAL_PROMPT="0",
                        LC_ALL="C", GIT_AUTHOR_NAME="Fixture", GIT_AUTHOR_EMAIL="fixture@example.invalid",
                        GIT_COMMITTER_NAME="Fixture", GIT_COMMITTER_EMAIL="fixture@example.invalid")
        self.git("init", "-q")
        self.git("remote", "add", "origin", "https://github.com/" + REPO + ".git")
        scripts = self.root / "scripts"
        scripts.mkdir()
        for file in ("submission_card.py", "palomar-submit.sh", "palomar-monitor.py"):
            shutil.copy2(ROOT / "scripts" / file, scripts)
        (self.root / ".gitignore").write_text("/.palomar/\n")
        (self.root / "Challenge.lean").write_bytes(b"fixture only\n")
        (self.root / "comparator.json").write_text(json.dumps(dict(
            challenge_module="Challenge", solution_module="Solution", theorem_names=THEOREMS)))
        (self.root / ".audit-pin").write_text(json.dumps(dict(
            challenge_sha256=self.digest("Challenge.lean"), comparator_sha256=self.digest("comparator.json"),
            same_model_audit=False)))
        (self.root / "CITATION.cff").write_text(
            "title: Archive\nrepository-code: https://github.com/Example/fixture\n"
            "authors:\n  - family-names: Author\n    given-names: Example\n")
        (self.root / ".zenodo.json").write_text(json.dumps(dict(
            title="Archive", creators=[dict(name="Author, Example")], description=PRIVATE)))
        rows = [dict(lean=t, status="proved") for t in THEOREMS]
        rows.append(dict(lean=THEOREMS[2], status="partial"))
        self.metadata = dict(version="v0.4", project=dict(
            name="Registry", authors=["Example Author"], responsible_maintainers=[dict(name="Example Author")]),
            status=dict(scope="At most 12 vertices"), fidelity=dict(divergences="No wiring uniqueness"),
            automation=dict(methods=[dict(method="manual", models=[], prompting_notes=PRIVATE)]),
            alignment=dict(statements=rows), review=dict(notes=PRIVATE), related_formalizations=[dict(id=ENTRY)])
        self.freeze()

    def digest(self, name):
        return hashlib.sha256((self.root / name).read_bytes()).hexdigest()

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.root, env=self.env, text=True).strip()

    def freeze(self):
        (self.root / "formalization.yaml").write_text(json.dumps(self.metadata))
        self.git("add", ".gitignore", "scripts", ".audit-pin", "formalization.yaml", "CITATION.cff",
                 "comparator.json", ".zenodo.json", "Challenge.lean")
        self.git("commit", "-qm", "synthetic fixture")
        self.sha = self.git("rev-parse", "HEAD")

    def preview(self, *options, ok=True):
        p = subprocess.run(["python3", "-IB", "scripts/submission_card.py", REPO, self.sha, *options],
                           cwd=self.root, env=self.env, capture_output=True, text=True)
        self.assertEqual(p.returncode == 0, ok, p.stderr)
        for marker in (PRIVATE, ENTRY):
            self.assertNotIn(marker, p.stdout + p.stderr)
        self.assertFalse((self.root / "calls").exists())
        return json.loads(p.stdout) if ok else p.stderr

    def test_card_and_reference(self):
        (self.root / "formalization.yaml").write_text("uncommitted changes")
        full = self.preview()
        ref = self.preview("--reference")
        self.assertEqual(ref, full["reference"])
        self.assertEqual(ref["theorem_names"], THEOREMS)
        self.assertEqual(ref["alignment_rows"], list(range(1, 8)))
        self.assertEqual(ref["commit"], self.sha)
        self.assertNotIn("Author", str(ref))
        self.assertNotIn("authorization_relationship", str(full))
        self.assertEqual(full["Palomar"]["registry_title"], "Registry")
        self.assertEqual(full["Zenodo"]["title"], "Archive")
        self.assertIsNone(full["ORCID"]["all_versions_doi"])
        self.assertEqual(full["Palomar"]["scope"], "At most 12 vertices")
        self.assertEqual(full["Palomar"]["divergences"], "No wiring uniqueness")
        self.assertTrue(full["Palomar"]["identity_lookup"].endswith(
            hashlib.sha256(b"example/fixture\0\0comparator.json").hexdigest() + ".json"))

    def test_manual_models_may_be_omitted(self):
        self.metadata["automation"]["methods"] = [{"method": "manual"}]
        self.freeze()
        self.assertEqual(self.preview()["Palomar"]["methods"], [{"method":"manual", "models":[]}])
        self.check_delivery("maintainer", "new")

    def test_missing_or_malformed_model_data(self):
        for record in ({"method":"agent"}, {"method":"manual", "models":"bad"}):
            self.metadata["automation"]["methods"] = [record]
            self.freeze()
            self.assertIn("model list", self.preview(ok=False))

    def test_pin_drift(self):
        (self.root / "Challenge.lean").write_text("changed")
        self.freeze()
        self.assertIn("pin mismatch", self.preview(ok=False))

    def test_missing_target(self):
        self.metadata["alignment"]["statements"].pop(1)
        self.freeze()
        self.assertIn("alignment row", self.preview(ok=False))

    def test_archive_conflict(self):
        (self.root / ".zenodo.json").write_text('{"title":"wrong"}')
        self.freeze()
        self.assertIn("archive titles", self.preview(ok=False))

    def test_preflight(self):
        # Exercise the actual inline input validation with synthetic GITHUB_OUTPUT.
        inline = textwrap.dedent(WORKFLOW.split("python3 -I - <<'PY'\n")[1].split("\n          PY")[0])
        self.assertNotIn("default:", WORKFLOW)
        self.assertIn("options:\n          - Choose a relationship\n", WORKFLOW)
        out = self.root / "outputs"
        for rel, commit, req, good in [
            (REL["maintainer"], self.sha, "a" * 12, True), (REL["approved"], self.sha, "b" * 12, True),
            ("", self.sha, "a" * 12, False), ("Choose a relationship", self.sha, "a" * 12, False),
            ("approved", self.sha, "a" * 12, False), (REL["approved"] + "\n", self.sha, "a" * 12, False),
            (REL["approved"], "0" * 40, "a" * 12, False), (REL["approved"], self.sha, "short", False),
        ]:
            out.write_text("")
            env = dict(self.env, INPUT_COMMIT=commit, INPUT_REQUEST_ID=req, INPUT_AUTH_REL=rel,
                       GITHUB_OUTPUT=str(out))
            p = subprocess.run(["python3", "-I", "-"], cwd=self.root, env=env,
                               text=True, input=inline, capture_output=True)
            self.assertEqual(p.returncode == 0, good, p.stderr)
            if good:
                fields = dict(line.split("=", 1) for line in out.read_text().splitlines())
                self.assertEqual(json.loads(fields["options_json"]), dict(
                    comparator_config_path="comparator.json", authorization_relationship=rel))
                self.assertEqual(fields["challenge_sha256"], self.digest("Challenge.lean"))
                self.assertRegex(fields["render_request_id"], "^" + req + "[a-f0-9]{20}$")
            else:
                self.assertEqual(out.read_text(), "")

    def fallback(self, args, *, answer=None, fail=False):
        env = self.env.copy()
        if fail:
            env["FAIL_VERIFY"] = "yes"
        master, tty = pty.openpty()
        try:
            # Keep a distinct group without making the helper a controlling
            # terminal's session leader. Do not leave echoed input to drain.
            mode = termios.tcgetattr(tty)
            mode[3] &= ~termios.ECHO
            termios.tcsetattr(tty, termios.TCSANOW, mode)
            group = dict(process_group=0) if sys.version_info >= (3, 11) else dict(preexec_fn=os.setpgrp)
            if answer is not None:
                os.write(master, (answer + "\n").encode())
            p = subprocess.run(["/bin/bash", "scripts/palomar-submit.sh", *args], cwd=self.root, env=env,
                               stdin=tty if answer is not None else subprocess.DEVNULL,
                               capture_output=True, text=True, timeout=15, **group)
        finally:
            os.close(master)
            os.close(tty)
        self.assertNotIn("private-only", p.stdout + p.stderr)
        return p

    def test_explicit_choices_only(self):
        args = [REPO, self.sha, "approved", "new"]
        for values, answer in [(args[:2], ""), (args[:3], ""), (args, None),
                               ([REPO, self.sha, "auto", "new"], "auto"),
                               ([REPO, self.sha, "approved", "old"], "approved"),
                               (["Other/repo", *args[1:]], "approved"),
                               ([REPO, "0"*40, *args[2:]], "approved")]:
            self.assertNotEqual(self.fallback(values, answer=answer).returncode, 0)
        for target, answer in [("new", "maintainer new"), ("new", "approved"),
                               ("new", ""), ("new", "approved " + ENTRY),
                               (ENTRY, "approved new"), (ENTRY, "approved " + ENTRY[:-1] + "7")]:
            with self.subTest(target=target, answer=answer):
                p = self.fallback([*args[:3], target], answer=answer)
                self.assertEqual(p.returncode, 0)
                self.assertIn("Cancelled before intake", p.stdout)
                self.assertFalse((self.root / ".palomar").exists())
        self.assertFalse((self.root / "calls").exists())

    def test_existing_storage_is_protected(self):
        folder = self.root / ".palomar"
        folder.mkdir()
        (folder / "token").write_text(PRIVATE)
        p = self.fallback([REPO, self.sha, "maintainer", "new"], answer="maintainer new")
        self.assertNotEqual(p.returncode, 0)
        self.assertFalse((self.root / "calls").exists())

    def check_delivery(self, rel, target, fail=False):
        answer = f"{rel} {target}"
        p = self.fallback([REPO, self.sha, rel, target], answer=answer, fail=fail)
        self.assertEqual(p.returncode == 0, not fail, p.stderr)
        self.assertIn(REL[rel], p.stdout)
        sent = json.loads((self.root / "sent").read_text())
        expected = dict(repository=REPO, commit=self.sha,
                        comparator_config_path="comparator.json", authorization_relationship=rel)
        if target != "new":
            expected["existing_id"] = target
        self.assertEqual(sent, expected)
        calls = (self.root / "calls").read_text()
        events = [json.loads(line) for line in calls.splitlines()]
        self.assertEqual([event[-1].split("/")[-1] if event[0] == "curl" else event[5]
                          for event in events], ["submit", "POST", "POST", "verify", "GET", "DELETE", "GET", "DELETE"])
        self.assertNotIn(PRIVATE, calls)
        receipt = self.root / ".palomar/token"
        if fail:
            self.assertFalse(receipt.exists())
            self.assertIn("Reconcile", p.stderr)
            self.assertTrue(receipt.with_name("intake-pending").is_file())
            self.assertNotEqual(self.fallback([REPO, self.sha, rel, target], answer=answer).returncode, 0)
            self.assertEqual((self.root / "calls").read_text(), calls)
        else:
            self.assertFalse(receipt.with_name("intake-pending").exists())
            self.assertEqual(receipt.stat().st_mode & 0o777, 0o600)
            self.assertEqual(json.loads(receipt.read_text()), dict(access_token=PRIVATE, submission_id=SID))

    def test_maintainer_new(self):
        self.check_delivery("maintainer", "new")

    def test_approved_version(self):
        self.check_delivery("approved", ENTRY)

    def test_ambiguous_delivery_no_retry(self):
        self.check_delivery("approved", "new", fail=True)

    def held(self, rel="maintainer", target="new", **settings):
        self.env.update(settings)
        args = [REPO, self.sha, rel, target]
        answer = f"{rel} {target}"
        p = self.fallback(args, answer=answer)
        self.assertNotEqual(p.returncode, 0)
        self.assertIn("Do not resubmit", p.stderr)
        marker = self.root / ".palomar/intake-pending"
        self.assertEqual(marker.stat().st_mode & 0o777, 0o600)
        self.assertIn("Find my submissions", p.stderr)
        self.assertNotIn("private-only", marker.read_text())
        self.assertNotIn("access_token", marker.read_text())
        self.assertNotIn("pending_secret", marker.read_text())
        self.assertEqual(json.loads(marker.read_text().splitlines()[0]), dict(
            phase="submit_started", repository=REPO, commit=self.sha, target=target,
            relationship=rel, comparator_config_path="comparator.json"))
        calls = self.root / "calls"
        before = calls.read_bytes()
        self.assertNotIn(b"private-only", before)
        self.assertNotEqual(self.fallback(args, answer=answer).returncode, 0)
        self.assertEqual(calls.read_bytes(), before)
        events = [json.loads(line) for line in before.splitlines()]
        return p.stderr, marker.read_text(), events

    def refusal(self, status, **opts):
        body = json.dumps(dict(error=PRIVATE, detail=PRIVATE, problems=[PRIVATE],
                               pending_secret=PRIVATE, access_token=PRIVATE, **opts))
        err, _, events = self.held(REJECT=str(status), BODY=body, DELAY="123",
                                   AT="verify" if status == 409 else "submit")
        self.assertIn(f"HTTP {status}", err)
        self.assertFalse((self.root / ".palomar/token").exists())
        self.assertEqual(len(events), 8 if status == 409 else 1)
        return err

    def test_bad_input(self):
        self.assertIn("problem_count=1", self.refusal(400))

    def test_duplicate_after_verification(self):
        err = self.refusal(409, existing_submission_id="1234abcdef56", proof_consumed=True)
        self.assertIn("existing_submission_id=1234abcdef56", err)
        self.assertIn("proof_consumed=true", err)
        self.assertIn('"existing_submission_id": "' + SID + '"',
                      (self.root / ".palomar/intake-pending").read_text())

    def test_rate_limit(self):
        self.assertIn("retry_after_seconds=123", self.refusal(429))

    def test_unavailable(self):
        err = self.refusal(503, proof_consumed="unknown")
        self.assertIn("proof_consumed=unknown", err)
        self.assertIn("retry_after_seconds=123", err)

    def test_bad_fields_never_echo(self):
        err, _, _ = self.held(REJECT="409", BODY=json.dumps(dict(existing_submission_id=PRIVATE,
                              proof_consumed=PRIVATE)), DELAY=PRIVATE)
        self.assertNotIn("existing_submission_id", err)

    def test_lost_tag_response_never_deletes_uncertain_ref(self):
        _, marker, events = self.held(LOST_TAG="1")
        self.assertIn("tags/palomar-verify-fixture123", marker)
        self.assertEqual(len(events), 2)

    def test_lost_gist_response_retains_lookup(self):
        _, marker, events = self.held(LOST_GIST="1")
        self.assertIn("possible_gist", marker)
        self.assertIn("palomar-verify-fixture123", marker)
        self.assertEqual([e[5] for e in events[1:]], ["POST", "POST", "GET", "DELETE"])

    def test_lost_submit_response(self):
        _, marker, events = self.held(LOST_SUBMIT="yes")
        self.assertEqual(len(events), 1)
        self.assertNotIn("tag_started", marker)

    def test_lost_verify_response(self):
        _, marker, events = self.held("approved", ENTRY, FAIL_VERIFY="yes")
        self.assertIn("verify_started", marker)
        self.assertNotIn("verify_replied", marker)
        self.assertFalse((self.root / ".palomar/token").exists())
        self.assertEqual([e[5] for e in events[4:]], ["GET", "DELETE", "GET", "DELETE"])

    def test_bad_token_retains_id(self):
        _, marker, _ = self.held(REPLY=json.dumps(dict(submission_id=SID, access_token="bad")))
        self.assertIn("verify_replied", marker)
        self.assertIn(SID, marker)
        self.assertFalse((self.root / ".palomar/token").exists())

    def test_missing_token_retains_id(self):
        _, marker, _ = self.held(REPLY=json.dumps(dict(submission_id=SID)))
        self.assertIn(SID, marker)
        self.assertFalse((self.root / ".palomar/token").exists())

    def test_ambiguous_reply_never_selects_id(self):
        _, marker, _ = self.held(REPLY='{"submission_id":"1234abcdef56","submission_id":"abcd1234abcd"}')
        self.assertNotIn("submission_id", marker)
        self.assertFalse((self.root / ".palomar/token").exists())

    def test_secret_in_id_slot_never_retained(self):
        value = "a" * 32
        err, marker, _ = self.held(REPLY=json.dumps(dict(submission_id=value, access_token=value)))
        self.assertNotIn(value, err + marker)
        self.assertFalse((self.root / ".palomar/token").exists())

    def test_invalid_id_never_retained(self):
        _, marker, _ = self.held(REPLY=json.dumps(dict(submission_id="bad\nid", access_token=PRIVATE)))
        self.assertNotIn("submission_id", marker)
        self.assertFalse((self.root / ".palomar/token").exists())

    def test_receipt_install_failure_preserves_id_and_other_file(self):
        _, marker, events = self.held(BLOCK_RECEIPT="yes")
        self.assertIn("verify_replied", marker)
        self.assertIn(SID, marker)
        self.assertNotIn("receipt_saved", marker)
        self.assertEqual((self.root / ".palomar/token").read_text(), "other receipt")
        self.assertFalse(list((self.root / ".palomar").glob(".token.*.new")))
        self.assertEqual(sum(e[5] == "DELETE" for e in events), 2)

    def test_unconfirmed_gist_never_verified_or_deleted(self):
        _, marker, events = self.held(BAD_GIST="yes")
        self.assertNotIn("verify_started", marker)
        self.assertIn("abcdef123", marker)
        self.assertEqual([e[5] for e in events[1:]], ["POST", "POST", "GET", "DELETE"])
        self.assertIn("git/refs/tags", events[-1][6])

    def test_edited_gist_untouched(self):
        _, marker, events = self.held(EDITED_GIST="yes")
        self.assertIn("receipt_saved", marker)
        self.assertEqual(events[-1][5:], ["GET", "gists/abcdef123"])
        self.assertEqual(sum(e[5] == "DELETE" for e in events), 1)

    def check_group(self, phase, expected, sig="SIGINT"):
        _, marker, events = self.held(INTERRUPT=phase, GROUP_SIGNAL=sig)
        self.assertEqual((self.root / "survived").read_text(), phase)
        self.assertEqual([e[-1].split("/")[-1] if e[0] == "curl" else e[5] for e in events], expected)
        record = [json.loads(line) for line in marker.splitlines()]
        self.assertEqual(sum("cleaned" in r for r in record), expected.count("DELETE"))
        receipt = self.root / ".palomar/token"
        if "verify" in expected:
            self.assertIn({"phase":"verify_replied", "submission_id":SID}, record)
            self.assertIn({"phase":"receipt_saved"}, record)
            self.assertEqual(receipt.stat().st_mode & 0o777, 0o600)
            self.assertEqual(json.loads(receipt.read_text()), dict(access_token=PRIVATE, submission_id=SID))
        else:
            self.assertNotIn("verify_started", marker)
            self.assertFalse(receipt.exists())
        return marker

    def test_group_signal_during_submit(self):
        self.check_group("submit", ["submit"])

    def test_group_signal_during_tag(self):
        marker = self.check_group("tag", ["submit", "POST", "GET", "DELETE"], "SIGHUP")
        self.assertIn("tag_created", marker)
        self.assertNotIn("gist_started", marker)

    def test_group_signal_during_gist(self):
        marker = self.check_group("gist", ["submit", "POST", "POST", "GET", "DELETE", "GET", "DELETE"],
                                  "SIGTERM")
        self.assertIn("abcdef123", marker)

    def test_group_signal_during_verify(self):
        self.check_group("verify", ["submit", "POST", "POST", "verify", "GET", "DELETE", "GET", "DELETE"])

    def test_group_signal_during_tag_cleanup(self):
        self.check_group("tag_cleanup", ["submit", "POST", "POST", "verify", "GET", "DELETE", "GET", "DELETE"])

    def test_group_signal_during_gist_cleanup(self):
        self.check_group("gist_cleanup", ["submit", "POST", "POST", "verify", "GET", "DELETE", "GET", "DELETE"])

    def check_interruption(self, sig):
        _, marker, events = self.held(SIGNAL=sig)
        self.assertIn("abcdef123", marker)
        self.assertEqual([e[5] for e in events[1:]], ["POST", "POST", "GET", "DELETE", "GET", "DELETE"])
        self.assertFalse((self.root / ".palomar/token").exists())

    def test_terminate_after_gist(self):
        self.check_interruption("SIGTERM")

    def test_hangup_after_gist(self):
        self.check_interruption("SIGHUP")

    def test_first_cleanup_fails(self):
        err, marker, events = self.held(FAIL_TAG_DELETE="1")
        self.assertIn("tag cleanup", err)
        self.assertIn("abcdef123", marker)
        self.assertEqual(events[-1][5:], ["DELETE", "gists/abcdef123"])
        self.assertTrue((self.root / ".palomar/token").is_file())

    def test_changed_tag_is_untouched(self):
        _, _, events = self.held(MOVED="1")
        self.assertEqual([e[6] for e in events if e[5] == "DELETE"], ["gists/abcdef123"])

    def test_interrupt_during_cleanup(self):
        _, _, events = self.held(CTRL_C="1")
        self.assertEqual(events[-1][5:], ["DELETE", "gists/abcdef123"])


if __name__ == "__main__":
    unittest.main()
