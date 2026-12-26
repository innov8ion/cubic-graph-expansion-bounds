# Sharp Bounds and Corrections for Power-of-Two Cycle Avoidance in Cubic Graph Expansions

This Lean 4 formalization proves six results about finite simple graphs. [Challenge.lean](Challenge.lean) states the six theorems and [Solution.lean](Solution.lean) proves them using [the shared definitions](SmallGraphsPowerCycles/Defs.lean).

A square in a cubic graph can disappear when vertices are replaced by small graphs. This leads to two different minima in Daniel Garcia’s [Section 6 construction](https://arxiv.org/abs/2609.04686v1). The first counts vertices **before** replacement, the second **after** replacement.

| Target | What is minimized | Conditions |
| --- | --- | --- |
| `squareMinimum` | **14 base vertices** | The base has a square. Some expansion avoids 4-, 8- and 16-cycles. Expansion size is unrestricted. |
| `optimum`, `uniqueBase` | **78 expanded vertices** | The nonempty base has at most 12 vertices. Squares are allowed. The expansion avoids 4-, 8- and 16-cycles. Among these nonempty cubic bases of order at most 12, only the Petersen graph with one vertex replaced by a triangle attains 78, up to base isomorphism. |
| `sharpGirth` | **11 edges in a shortest base cycle** | Replace every vertex by H₁₅. The expansion must avoid cycles of lengths 4, 8, 16, 32 and 64 simultaneously. |

All bases are finite simple cubic graphs. A square is a simple 4-cycle and may have chords. Disconnected bases are allowed. No uniqueness of the wiring or expanded graph is asserted.

## What changes in Garcia’s argument

**Squares.** Proposition 6.1 considers square-free cubic bases with at most 12 vertices and the fixed Section 6 library. Its proof also says that a square is fatal for every assignment. The 14-vertex base gives a counterexample to that unrestricted assertion. It leaves the proposition intact. The minimum of 78 expanded vertices holds for all nonempty simple cubic bases through order 12.

**Girth.** Garcia’s abstract and introduction rule out all bases of girth at most 13 for the H₁₅ construction. Here a base of girth 11 admits a wiring that avoids all five lengths. Conversely, for every successful wiring every base cycle has length at least 11. This does not guarantee success for each base of girth 11. Lemma 5.2 requires an additional counting inequality and is unaffected.

**Attachments.** We read the last cases of Proposition 6.2 as exclusions among gadgets avoiding 4- and 8-cycles. The two theorems drop the distance restrictions. Every simple graph on 10 or 11 vertices with eight vertices of degree three and the rest of degree two has a simple 4- or 8-cycle. The two orders correspond to `twoTerminals` and `threeTerminals`, respectively. Adjacent terminals, common neighbours and disconnected graphs are allowed. No bound on path lengths is assumed.

## How to read the definitions

- A cycle uses Mathlib’s `SimpleGraph.Walk.IsCycle`, with length measured in edges.
- Section 6 allows a bare vertex, a triangle, H₇ or H₇′ independently at each vertex. All bijections between neighbours and labels 0, 1, 2 are permitted. In H₇, label 0 is the distinguished terminal. Swapping v with w, a with b and c with d preserves the edges and fixes u. Thus the six assignments include both orders for each of Garcia’s three choices of the neighbour facing u. In H₇′, the three terminals share a neighbour and each meets a different corner of a triangle. Any terminal permutation extends by permuting the corresponding corners. These symmetry observations explain the conventions. The statements allow all assignments directly. A bare vertex receives all three links at its only vertex.
- `Garcia.Census.live` retains 1, 3 or 7 vertices per copy. Both order and cycle tests use this induced expansion. The fixed neighbour table and port assignment in `uniqueBase` give one attainment example. The comparison with every attaining base quantifies over arbitrary designs and wirings.
- Uniform H₁₅ replacement is separate from that library. The three labels are 14, 7 and 0, corresponding to z, u_B and u_A. The power index runs from 0 to 6. Simple graphs have no simple cycles of length 1 or 2.
- [Basic.lean](SmallGraphsPowerCycles/Basic.lean) supplies disconnected examples of the two terminal degree profiles. Each minimum includes attainment. The universal parts of the girth and base uniqueness statements are paired with explicit existence or attainment clauses.

The scope leaves open the unrestricted cubic minimum, the full gadget classification and the Erdős–Gyárfás conjecture.

## Sources and related work

[Geoffrey Exoo](https://arxiv.org/abs/1403.5636) gives the replacement construction and the 78-vertex graph. [Daniel Garcia](https://arxiv.org/abs/2609.04686v1) gives the window method, the library and the orientation analysis. The [supplement](https://doi.org/10.5281/zenodo.22180583) includes the base and gadget searches. This candidate builds on [David I. Goldstick’s earlier Lean formalization](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000172&version=1) and has a separate set of comparison targets.

[Alp Albayrak, v1.2](https://doi.org/10.5281/zenodo.24735880) states the necessary girth bound and reports the exclusion below 78 for connected bases through order 12, squares included, with a different library. Replacing H₇′ by H₇ preserves order and can only shrink the available terminal path sets. Applying the connected bound to each component then gives the lower bound for this library. The Lean proof checks the bounded problem directly. [Ripatti’s abstract](https://isem.irk.ru/conferences/mopt2017/Abstracts/BAIKAL_2017_paper_138.pdf) states a broader claim about 78. The present scope is restricted to the specified library and base orders.

For the order-14 construction, regrouping one H₇ in the 78-vertex example changes its base. Related work includes [de Vallibus on the decomposition of H₇](https://github.com/devallibus/math-proofs/blob/HEAD/writeups/de-vallibus-f6-graph-n8644.md#L41) and [a search at base order 14 that stopped at expanded order 76](https://github.com/kyleglsn22-spec/open-problems-lab/blob/main/explorer/erdos64/README.md#L163-L170). The minimum concerns the representation of the graph. No new expanded graph is claimed.

[Sachs’s prescribed cycle theorem](https://doi.org/10.1112/jlms/s1-38.1.423), as restated by [Boben, Jajcay and Pisanski](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v22i1p77), gives another route to girth-11 attainment by prescribing a single 11-cycle and no other short cycle through length 16, then pointing the special ports off that cycle. The direct construction in Lean uses a cubic auxiliary graph from [Exoo, Goedgebeur, Jooken, Stubbe and Van den Eede](https://arxiv.org/abs/2511.07247v3).

Garcia’s supplement includes a connected two-terminal search at order 10 without a separation condition. For connected gadgets, [OvermanOu, Paper III](https://github.com/OvermanOu/erdos-gyarfas-results/blob/1784b14eed8bb8d0153059ad7610ab3465aa2910/paper3_semidirect_and_gadgets/paper3_semidirect_and_gadgets.tex#L76-L82) covers the two-terminal case and [Albayrak, Theorem 2](https://doi.org/10.5281/zenodo.24735880) states a three-terminal classification. Aryan Doshi reports computations allowing adjacent terminals for [order 10](https://github.com/adoshi-6/erdos-problem-64-research/blob/f34cf0bd001565c8561ef4dafc239e58fdebf587/notes/note3-dyadic-delay-gadgets/scripts/day7_two_attachment_lrat_results.json#L53-L64) and [order 11](https://github.com/adoshi-6/erdos-problem-64-research/blob/f34cf0bd001565c8561ef4dafc239e58fdebf587/notes/note3-dyadic-delay-gadgets/scripts/three_attachment_lrat_results.json#L38-L49). The proofs assume none of these computations. We make no claim of priority.

## How the proofs work

### The two orders in Section 6

[FourteenSquare](SmallGraphsPowerCycles/Lemmas/FourteenSquare.lean) gives a base with the square 0–10–12–11–0. It uses two bare vertices, two triangles and ten copies of H₇, giving 2 + 6 + 70 = 78 vertices. Regrouping the triangles and one bare vertex recovers one H₇ in the 12-vertex presentation. The maps in `recovery` give a graph isomorphism, with both inverses and adjacency checked on the live vertices. Both presentations therefore describe the same expanded graph up to relabelling.

For the lower bounds, [Universal](SmallGraphsPowerCycles/Lemmas/Universal.lean) handles every nonempty simple cubic base through order 12. The degree sum forces even order. After ordering adjacency rows, the certificates for orders 4, 6, 8, 10 and 12 show that each remaining graph is isomorphic to a listed representative. They require neither connectivity nor absence of squares.

For each representative, a safe expansion must satisfy inequalities from its base cycles. The proof records the size of each replacement and which neighbour receives label 0. H₇′ allows internal paths of every length from 2 to 6 between any two distinct terminals. The path sets for H₇ are subsets of these. Thus a necessary test using the narrower intervals covers **both** seven-vertex choices. [Tree](SmallGraphsPowerCycles/Lemmas/Tree.lean) checks branches for the three possible sizes and, where needed, every neighbour that can face label 0. Each leaf exceeds a size limit or exhibits a cycle that violates a necessary inequality.

For each representative of order *n* ≤ 12 containing a square, the exclusion reaches **seven times the base order**, covering every possible expansion. This rules out every base containing a square through order 12, and parity rules out 13. For the remaining square-free representatives other than the split Petersen base, the exclusion reaches 78. For that representative it reaches 77, and [Witness](SmallGraphsPowerCycles/Lemmas/Witness.lean) attains 78. [Expansion](SmallGraphsPowerCycles/Lemmas/Expansion.lean) relates these sums to the number of live vertices and transfers cycle avoidance to the graph used in the bounds.

### The girth threshold

With a bijection onto the three H₁₅ ports at every vertex, consider a base cycle of length ℓ. Let *a* count visits at which the cycle uses the distinguished port. The expansion then realizes every length from 6ℓ − 2*a* to 15ℓ. This interval contains 32 for ℓ from 3 to 5 and 64 for ℓ from 6 to 10. [Threshold](SmallGraphsPowerCycles/Lemmas/Threshold.lean) uses this for necessity.

For attainment, remove one vertex from each of eleven copies of a cubic graph of girth at least 17. Join the 33 exposed neighbours bijectively to the vertices of three disjoint 11-cycles. Every base cycle of length at most 16 lies on one of those rings. Point each ring vertex’s distinguished port away from the ring. Each ring then contributes lengths starting at 66, and longer base cycles contribute at least 68. [SharpResult](SmallGraphsPowerCycles/Lemmas/SharpResult.lean) also checks cycles internal to a copy via the H₁₅ spectrum.

### The two terminal profiles

[TerminalCore](SmallGraphsPowerCycles/Lemmas/TerminalCore.lean) relabels any finite simple graph with either degree profile so that the degree-two vertices come first. At order 10 there are two such vertices and at order 11 there are three. All remaining vertices have degree three. It orders rows only within each class. If both forbidden cycle lengths were absent, the graph would satisfy every retained clause. Lean validates the degree, ordering and cycle clauses and the propagation steps leading to the empty clause. The proof transports the cycle conclusion back to the original graph.

## Reproducing the checks

With the pinned Lean and Mathlib dependencies available, run the following from the repository root.

```sh
python3 -B tools/regenerate.py --check
lake build
./scripts/check-lemma.sh Solution
./scripts/check-lemma.sh SmallGraphsPowerCycles.Basic SmallGraphsPowerCycles.twoSanity SmallGraphsPowerCycles.threeSanity
./scripts/check-lemma.sh SmallGraphsPowerCycles.Lemmas.Checks Garcia.Checks.rejectEmpty Garcia.Checks.rejectSelf Garcia.Checks.rejectCollapse Garcia.Checks.rejectCycle Garcia.Checks.rejectMark
./scripts/check-statements.sh
./scripts/print-statements.sh
```

The [generator notes](tools/README.md) describe the inputs and the role of CaDiCaL. The named checks inspect axiom dependencies. The statement check compares exports, and the last command prints the elaborated declarations. The [metadata](formalization.yaml) records scope and AI assistance.

## Results in Garcia v1 and the extensions

Only the six declarations named in [comparator.json](comparator.json) are comparison targets. The table also lists supporting lemmas and identifies results outside this formalization.

<!-- results-table:begin -->
| In the paper | Lean declaration | Status | Note |
|---|---|---|---|
| arXiv:2609.04686v1, Section 1, equation (1), elementary reformulation via f(k) | none | not formalized | Outside the scope of this submission. |
| arXiv:2609.04686v1, Theorem 2.1 (also abstract, introduction and Table 1), orders through 23 | none | not formalized | Outside the scope of this submission. |
| arXiv:2609.04686v1, Corollary 2.2, lower bound 24 and sharpness for avoiding 4 and 8 | none | not formalized | Outside the scope of this submission. |
| arXiv:2609.04686v1, Section 2.1, Table 1 caption, four-cycle bound | none | not formalized | Outside the scope of this submission. |
| arXiv:2609.04686v1, Section 2.1, existence of a labelling satisfying the lexicographic row constraints | `Garcia.Terminal.orderExists` | adapted | The symmetry lemma orders rows within two label classes, used here for the two degrees. Taking a single class recovers the unrestricted row order. It is a supporting lemma, not a compared target. |
| arXiv:2609.04686v1, Section 2.1 general SAT encoding soundness and validation runs, and Remark 2.3, minimal-counterexample reductions | none | not formalized | Outside the scope of this submission. |
| arXiv:2609.04686v1, Lemma 3.2, window lemma | `SmallGraphsPowerCycles.windowLemma` | adapted | Supporting lemma for cubic bases with any internal graphs on a common label type and any attachment map. It characterizes possible lengths via internal cycles or base cycles with simple internal paths. Individual cycle projection is omitted. No separate comparison. |
| arXiv:2609.04686v1, Section 3, H7 and H15 cycle spectra, avoidance of powers of two and terminal path lengths | `SmallGraphsPowerCycles.gadgetSpectra` | proved | Supporting lemma for the spectra and path sets, without a separate comparison. Avoidance follows from the spectra. |
| arXiv:2609.04686v1, Section 3, H15 interval formula | `SmallGraphsPowerCycles.pathInterval`<br>`SmallGraphsPowerCycles.exactWindow` | adapted | Supporting lemmas for bijective H15 wiring. They express the interval by additive inequalities for cut walks and attainable window lengths. No separate comparison. |
| arXiv:2609.04686v1, Proposition 4.1 (also abstract and introduction) | none | not formalized | Outside the scope of this submission. |
| arXiv:2609.04686v1, Theorem 4.2 (also abstract, introduction and Appendix A construction) | none | not formalized | Outside the scope of this submission. |
| arXiv:2609.04686v1, Remark 4.3, G78 | `SmallGraphsPowerCycles.uniqueBase` | partial | For Remark 4.3, one explicit wiring on the split Petersen base gives a cubic expansion on 78 vertices with no cycle of length 4, 8 or 16. It leaves one vertex of the base triangle bare and uses eleven H7 copies. We do not identify this wiring with the literal orientation of the drawing. |
| arXiv:2609.04686v1, Remark 4.3, G420, literal orientation and count of valid orientations, and proof of Proposition 4.1, all 144 Hamiltonian cycles | none | not formalized | Outside the scope of this submission. |
| arXiv:2609.04686v1, Theorem 5.1 (also abstract and introduction), general bound and f(6) | none | not formalized | Outside the scope of this submission. |
| arXiv:2609.04686v1, Lemma 5.2, counting obstruction | none | not formalized | Outside the scope of this submission. |
| arXiv:2609.04686v1, Abstract and introduction, exclusion of bases of girth at most 13 | none | not formalized | For bijective H15 replacement avoiding 4-, 8-, 16-, 32- and 64-cycles, sharpGirth excludes all base cycles of length at most 10 and exhibits a successful base of girth 11. This contradicts the universal exclusion through girth 13. The conditional counting lemma has a separate hypothesis. |
| this formalization, sharp base girth for the uniform H15 replacement in arXiv:2609.04686v1, Sections 3 and 5 | `SmallGraphsPowerCycles.sharpGirth` | proved | For every finite simple cubic base and every bijective H15 wiring, simultaneous avoidance of cycles of lengths 4, 8, 16, 32 and 64 in the expansion forces every base cycle to have length at least 11. Some finite simple cubic base of girth exactly 11 admits a bijective H15 wiring whose expansion is cubic and avoids all five lengths. Albayrak v1.2, Section 2 after Lemma 4, gives the necessary bound. |
| arXiv:2609.04686v1, Section 5, exponent comparison, explicit numerical thresholds for 64, cage counts, AGL examples, edge counts and orientation tests | none | not formalized | Outside the scope of this submission. |
| arXiv:2609.04686v1, Proposition 6.1 (also abstract and introduction), optimal order 78 and uniqueness of base | `SmallGraphsPowerCycles.optimum`<br>`SmallGraphsPowerCycles.uniqueBase` | adapted | For Proposition 6.1 we allow all nonempty finite simple cubic bases of order at most 12, including those with squares. With bare vertices, triangles, H7 and H7 prime and arbitrary port bijections, the least expanded order avoiding 4-, 8- and 16-cycles is 78. Among these bases of order at most 12, only the Petersen graph with a vertex replaced by a triangle attains 78, up to base isomorphism. No wiring uniqueness is asserted. |
| this formalization, sharp base order addressing the square exclusion in the proof of arXiv:2609.04686v1, Proposition 6.1 | `SmallGraphsPowerCycles.squareMinimum` | proved | The least order of a finite simple cubic base containing a 4-cycle and admitting some expansion without 4-, 8- or 16-cycles is 14. The choices are bare, triangle, H7 and H7 prime with arbitrary port bijections. There is no expansion size or connectivity restriction. |
| arXiv:2609.04686v1, Proposition 6.2, order 11 with 3 attachments | `SmallGraphsPowerCycles.threeTerminals` | adapted | Every simple graph on 11 vertices with exactly 3 degree-two vertices and all other degrees three contains a 4- or 8-cycle. We allow adjacent terminals, common neighbours and disconnected graphs. |
| arXiv:2609.04686v1, Proposition 6.2, order 10 with 2 attachments | `SmallGraphsPowerCycles.twoTerminals` | adapted | Every simple graph on 10 vertices with exactly 2 degree-two vertices and all other degrees three contains a 4- or 8-cycle. We allow adjacent terminals, common neighbours and disconnected graphs. |
| arXiv:2609.04686v1, Proposition 6.2, vertex gadget exclusions and classification at 5, 7 and 9 and edge gadget counts and exclusions at 4, 6 and 8 | none | not formalized | No exhaustive classification or exclusion at these orders is targeted. |
| arXiv:2609.04686v1, Section 6, path lengths for bare vertices, triangles, H7 and H7 prime | `Garcia.Library.localSpec` | adapted | Supporting lemma for the four fixed edge lists. The internal path lengths are expressed with one added for a link. No separate comparison. |
| arXiv:2609.04686v1, Section 6, proposed two-terminal route and observed forbidden cycles | none | not formalized | The general path-spread argument and the search observation are outside scope. |
| arXiv:2609.04686v1, Proposition 7.1, short even cycles through order 19 | none | not formalized | Outside the scope of this submission. |
| arXiv:2609.04686v1, Section 7, lower bound 20 for the proposed base | none | not formalized | Outside the scope of this submission. |
| arXiv:2609.04686v1, Remark 7.2, congruence obstruction | none | not formalized | Outside the scope of this submission. |
| arXiv:2609.04686v1, Section 8, computational checks of graph data and DRAT certificates | none | not formalized | Outside the scope of this submission. |
| arXiv:2609.04686v1, Appendix A, exchange of v and w, 12 chord choices and coverage of 90 cycles | none | not formalized | Outside the scope of this submission. |
<!-- results-table:end -->
