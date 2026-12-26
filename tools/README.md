# Reproducing the certificate modules

From the repository root, use Python 3.9 or later with assertions enabled and
the CaDiCaL binary bundled with the Lean release in `lean-toolchain`, installed
in the default Elan toolchain directory. No third-party Python packages are
required.

```sh
python3 -B tools/regenerate.py --check
```

This generates the modules in a temporary directory and compares their bytes
with the Lean sources. Use `--write` only to replace those sources deliberately,
then rebuild the proofs. Other solver versions may choose different models or
proof hints. Neither Python nor CaDiCaL supplies an axiom to Lean.

## Inputs and checks

* `inputs.py` constructs clauses. The terminal problems have two or three
  degree-two vertices and eight degree-three vertices. Row comparisons stay
  within the two classes. Only degree, row order and forbidden cycles enter
  the terminal constraints. `pack.py` retains the dependencies of the empty
  clause and `emit.py` encodes their propagation hints. In Lean, `TerminalCore`
  justifies the retained inputs and `SatRup` checks the refutations.
* For the cubic bases, `graphs.py` proposes ordered models. The proof for
  each even order from 4 through 12 excludes any further ordered model and
  verifies permutations to the representatives. The proof in Lean covers
  disconnected graphs even if enumeration accidentally misses a component
  pattern. Such a mistake would leave an unproved exclusion or match.
* `data/trees{4,6,8,10,12}.json` stores proposed representatives, cycles and
  initial size trees from the finite search for this formalization.
  `designs.py` refines the trees by branching on neighbours facing port 0.
  These files are inputs to regeneration. Lean checks the actual cycles,
  branch coverage and every leaf, including the order bound used at that leaf.
  The conclusion for each representative is assembled in `Complete*`.
* `data/cover.json` is the auxiliary graph table inherited from the earlier
  Small Graphs formalization. `cover.py` identifies the source graph of
  Exoo et al. and adds truncated distance labels. Lean checks the concrete
  table's graph properties. The match with the published graph6 file is a
  provenance statement outside Lean.

The negative tests in `SmallGraphsPowerCycles/Lemmas/Checks.lean` exercise
invalid clauses, a self-reference, a collapsed permutation, invalid cycle
data and a change to the 78-vertex witness.
