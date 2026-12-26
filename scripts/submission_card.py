"""Offline preview for a trusted, populated root-layout checkout. No service calls."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
CONFIG = "comparator.json"
RELATIONSHIPS = {
    "maintainer": "I am a responsible author or maintainer",
    "approved": "I have approval from a responsible author or maintainer",
}


class Hold(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Hold(message)


def git(*args):
    return subprocess.check_output(
        ["git", "--no-replace-objects", *args], cwd=ROOT, stderr=subprocess.DEVNULL,
        env=dict(os.environ, GIT_NO_LAZY_FETCH="1", GIT_TERMINAL_PROMPT="0", GIT_ALLOW_PROTOCOL=""),
    )


def read_blob(commit, name):
    entry = git("ls-tree", commit, "--", name)
    require(entry.startswith((b"100644 blob ", b"100755 blob ")), f"Expected regular file {name}")
    return git("cat-file", "blob", f"{commit}:{name}")


def unique_keys(pairs):
    require(len(dict(pairs)) == len(pairs), "Ambiguous JSON keys")
    return dict(pairs)


def load_metadata(blob):
    # Match the existing Ruby YAML reader. Pass data only on stdin.
    reader = """
    input = STDIN.read
    def inspect_keys(node)
      if node.mapping?
        keys = node.children.each_slice(2).map { |key,_| key.value }
        abort unless keys.uniq.length == keys.length
      end
      (node.children || []).each { |child| inspect_keys(child) }
    end
    document = YAML.parse_stream(input)
    abort unless document.children.length == 1
    inspect_keys(document)
    puts JSON.generate(YAML.safe_load(input, permitted_classes: [Date], aliases: false))
    """
    return json.loads(subprocess.check_output(
        ["ruby", "-rdate", "-ryaml", "-rjson", "-e", reader],
        input=blob, stderr=subprocess.DEVNULL,
    ), object_pairs_hook=unique_keys)


def text(value):
    require(isinstance(value, str) and value.strip(), "Missing text in the committed metadata")
    return value.strip()


def names(values):
    require(isinstance(values, list) and values, "Missing project attribution")
    return [text(v["name"] if isinstance(v, dict) else v) for v in values]


def targets(config, key):
    items = config.get(key, [])
    require(isinstance(items, list) and all(text(s) == s for s in items)
            and len(set(items)) == len(items), f"Invalid {key}")
    return items


def method_summary(method):
    label = text(method["method"])
    models = method.get("models", []) if label == "manual" else method.get("models")
    require(isinstance(models, list), "Check automation model list in committed metadata")
    return {"method": label, "models": models}


def prepare(repo, commit):
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9-]*/[A-Za-z0-9_.-]+", repo)
            and repo.split("/")[1] not in (".", ".."), "Expected owner/repository")
    require(re.fullmatch("[0-9a-f]{40}", commit), "Expected full lowercase commit SHA")
    require((ROOT / ".git").exists() and git("rev-parse", "HEAD").decode().strip() == commit,
            "Use a dedicated checkout at the exact revision")
    origin = git("config", "--local", "--get", "remote.origin.url").decode().strip().lower()
    require(origin in {prefix + repo.lower() + suffix
                       for prefix in ("https://github.com/", "git@github.com:", "ssh://git@github.com/")
                       for suffix in ("", ".git")}, "Confirm the GitHub origin and repository")
    raw = {f: read_blob(commit, f) for f in
           ("Challenge.lean", CONFIG, ".audit-pin", "formalization.yaml", "CITATION.cff", ".zenodo.json")}
    pin = json.loads(raw[".audit-pin"], object_pairs_hook=unique_keys)
    for key, path in (("challenge_sha256", "Challenge.lean"), ("comparator_sha256", CONFIG)):
        require(pin[key] == hashlib.sha256(raw[path]).hexdigest(), f"Audit pin mismatch for {path}")
    cfg = json.loads(raw[CONFIG], object_pairs_hook=unique_keys)
    theorems = targets(cfg, "theorem_names")
    definitions = targets(cfg, "definition_names")
    require(theorems and not set(theorems).intersection(definitions) and
            "external_kernels" not in cfg and cfg["challenge_module"] == "Challenge"
            and cfg["solution_module"] == "Solution", "Check Comparator targets and layout")
    meta = load_metadata(raw["formalization.yaml"])
    cff = load_metadata(raw["CITATION.cff"])
    archive = json.loads(raw[".zenodo.json"], object_pairs_hook=unique_keys)
    require("TEMPLATE:" not in json.dumps([meta, cff, archive]), "Finish the template metadata")
    require(meta["version"] == "v0.4" and not meta.get("repository", {}).get("substantive_formalization"),
            "Use the manual card for other schemas or thin wrappers")
    require(text(archive["title"]) == text(cff["title"]), "Reconcile the two archive titles")
    require(cff.get("repository-code", "").removesuffix(".git").lower() ==
            "https://github.com/" + repo.lower(), "Confirm the citation repository")
    people = cff["authors"]
    require(people and len(people) == len(archive["creators"]), "Check archive attribution")
    authors = []
    for person, creator in zip(people, archive["creators"]):
        name = person.get("name") or f"{text(person['family-names'])}, {text(person['given-names'])}"
        orcid = person.get("orcid", "").removeprefix("https://orcid.org/")
        require(name == creator["name"] and orcid == creator.get("orcid", ""), "Check archive author or ORCID")
        authors.append({"name": name, "orcid": orcid or None})

    # Preserve every mapping. One declaration can have several source claims and scopes.
    mappings = []
    covered = set()
    for number, row in enumerate(meta["alignment"]["statements"], 1):
        lean = row["lean"]
        row_names = lean if isinstance(lean, list) else re.split(r"[\s,;]+", text(lean))
        selected = [name for name in theorems if name in row_names]
        if selected:
            require(not text(row["status"]).lower().startswith("not formalized"),
                    f"Reconcile alignment row {number}")
            covered.update(selected)
            mappings.append(number)
    require(covered == set(theorems), "A compared theorem has no alignment row")
    identity = hashlib.sha256((repo.lower() + "\0\0" + CONFIG).encode()).hexdigest()
    # This minimal, opt-in projection carries no verdicts, free-text notes, people or secrets.
    reference = {
        "format": "palomar-agent-template/reference-v1", "kind": "source-pointer-only",
        "repository": repo, "commit": commit, "project_path": "", "comparator_config_path": CONFIG,
        "formalization_metadata_path": "formalization.yaml", "theorem_names": theorems,
        "definition_names": definitions, "alignment_rows": mappings,
        "challenge_sha256": pin["challenge_sha256"], "comparator_sha256": pin["comparator_sha256"],
    }
    return {
        "reference": reference,
        "Palomar": {
            "identity_lookup": f"https://data.palomar-registry.org/registration-identities/{identity}.json",
            "registry_title": text(meta["project"]["name"]), "authors": names(meta["project"]["authors"]),
            "responsible_maintainers": names(meta["project"]["responsible_maintainers"]),
            "methods": [method_summary(m) for m in meta["automation"]["methods"]],
            "scope": text(meta["status"]["scope"]), "divergences": meta["fidelity"]["divergences"],
            "compared_theorems": len(theorems), "compared_definitions": len(definitions),
            "same_model_audit": pin.get("same_model_audit", "check manually"),
        },
        "GitHub_release": {"target_commit": commit, "tag": None},
        "Zenodo": {"title": archive["title"], "creators": authors, "release_doi": None},
        "ORCID": {"work_title": archive["title"], "all_versions_doi": None},
        "pending": ["Confirm identity, owner relationship and exact scope against the source",
                    "Check audit records, CI and both hosted preflights for this SHA",
                    "Owner decides on submission and registration separately",
                    "Confirm public entry and version before linking. Check release, DOI and ORCID separately"],
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repository")
    parser.add_argument("commit")
    parser.add_argument("--reference", action="store_true", help="Only the source pointer, still private")
    args = parser.parse_args()
    try:
        card = prepare(args.repository, args.commit)
    except Hold as exc:
        sys.exit(f"Hold: {exc}")
    except (OSError, subprocess.SubprocessError, KeyError, TypeError, ValueError, AttributeError):
        sys.exit("Hold: check local Git objects, origin, root layout, Ruby and populated metadata")
    print(json.dumps(card["reference"] if args.reference else card, indent=2, ensure_ascii=True))


if __name__ == "__main__":
    main()
