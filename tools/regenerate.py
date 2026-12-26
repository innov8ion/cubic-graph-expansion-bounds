#!/usr/bin/env python3
"""Regenerate the Lean certificates in a scratch directory before comparison."""
import argparse
import json
from pathlib import Path
import shutil
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode = True
import cover
import emit
import inputs

ROOT = Path(__file__).resolve().parents[1]
TARGET = ROOT / "SmallGraphsPowerCycles" / "Lemmas"


def render(directory):
    yield "CoverData", cover.render()
    toolchain = (ROOT / "lean-toolchain").read_text().strip().replace("/", "--").replace(":", "---")
    solver = Path.home() / ".elan/toolchains" / toolchain / "bin/cadical"
    if not solver.is_file():
        raise SystemExit(f"Missing CaDiCaL from the pinned Lean toolchain at {solver}")
    for n in (10, 11):
        yield from emit.terminals(n, *inputs.terminals(n, solver, directory))
    for n in (4, 6, 8, 10, 12):
        records = json.loads((ROOT / f"tools/data/trees{n}.json").read_bytes())
        yield from emit.basis(n, records, *inputs.bases(n, solver, directory))
        yield from emit.bounds(n, records)


def main():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    parser = argparse.ArgumentParser()
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--write", action="store_true")
    group.add_argument("--check", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory() as tmp:
        directory = Path(tmp)
        generated = set()
        for stem, text in render(directory):
            filename = stem + ".lean"
            assert filename not in generated
            generated.add(filename)
            (directory / filename).write_bytes(text.encode())
        existing = {p.name for pattern in ("Basis*.lean", "Designs*.lean", "Complete*.lean",
                                          "Free*.lean", "CoverData.lean")
                    for p in TARGET.glob(pattern)}
        if existing - generated:
            raise SystemExit(f"Stale modules: {sorted(existing - generated)}")
        for name in sorted(generated):
            dest = TARGET / name
            if args.write:
                shutil.copyfile(directory / name, dest)
            elif not dest.is_file() or dest.read_bytes() != (directory / name).read_bytes():
                raise SystemExit(f"Mismatch in {name}")
        print("Verified" if args.check else "Wrote", len(generated), "generated modules")


if __name__ == "__main__":
    main()
