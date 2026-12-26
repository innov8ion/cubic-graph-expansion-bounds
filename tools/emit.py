"""Render proof-carrying data. No graph property is assumed by Lean here."""

from collections import Counter, defaultdict

import designs
import graphs
from pack import table

PREFIX = "SmallGraphsPowerCycles.Lemmas."


def header(imports, ns):
    deps = "\n".join("public import " + PREFIX + m for m in imports)
    return f"""module
{deps}
@[expose] public section
namespace Garcia.{ns}
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
"""


def steps(start, end, proof, base):
    """Pack each group with its own word width, and justify it by reduction."""
    text = ""
    for j in range(start, end, 55):
        group = proof[j-base:min(j+55, end)-base]
        width = max(value.bit_length() for value in group)
        text += table(f"pf{j}", group, width, max(1, 10000 // width), j)
        text += f"theorem valid{j} : batch db pf{j} {j} {len(group)} = true := by decide +kernel\n"
    return text


def contradiction(base, end):
    text = f"""theorem unsat : Refuted db {base} := by
  apply refuted (len := {end-1}) _ (by decide +kernel)
  intro a ha h
"""
    for j in range(base, end, 55):
        text += f"  have h := batch_sound ha h valid{j}\n"
    return text + "  exact h\n"


def terminals(n, db, labels, proof):
    t, b = n - 8, len(labels)
    text = f"""module
public import {PREFIX}TerminalCore
public section
namespace Garcia.Free{n}
open TinyRup Garcia.Terminal
set_option maxRecDepth 4096
set_option maxHeartbeats 1800000
"""
    text += table("db", db, 2*n*n, 32, 0) + "@[expose] " + table("src", labels, 64, 96, 0)
    text += steps(b, len(db), proof, b) + contradiction(b, len(db))
    text += f"""theorem inputs : checked {n} {t} {b} src db = true := by decide +kernel
open scoped Classical in
theorem forced (G : SimpleGraph (Fin {n})) (hd : Sizes {t} G) :
    SmallGraphsPowerCycles.hasCycle G 4 ∨ SmallGraphsPowerCycles.hasCycle G 8 :=
  force inputs unsat G hd
end Garcia.Free{n}
"""
    yield f"Free{n}", text


def matching_labels(records, models):
    """Each blocking clause needs an explicit isomorphism and inverse."""
    def signature(g):
        return tuple(sorted(Counter(map(len, graphs.cycles(g))).items()))

    groups = defaultdict(list)
    for index, record in enumerate(records):
        groups[signature(record['graph'])].append(index)
    for graph in models:
        for index in groups[signature(graph)]:
            perm = graphs.iso(graph, records[index]['graph'])
            if perm is not None:
                break
        else:
            raise ValueError("missing representative")
        forward = sum(y << (4*x+8) for x, y in enumerate(perm))
        backward = sum(x << (4*y+56) for x, y in enumerate(perm))
        yield (1 << 104) + index + forward + backward


def basis(n, records, db, labels, proof, models):
    matches = list(matching_labels(records, models))
    src = [matches[x % (1 << 20)] if x >> 20 == 7 else x for x in labels]
    b, ns = len(src), f"Basis{n}"
    codes = [sum(1 << (i*n+j) for i, row in enumerate(r['graph']) for j in row)
             for r in records]
    text = table("db", db, 2*n*n, 32, 0) + table("src", src, 105, 56, 0)
    text += table("rep", codes, n*n, 32, 0)
    text += f"def good (i : ℕ) := valid {n} {len(records)} rep (src i) (db i)\n"
    end = f"end Garcia.{ns}\n"
    last = ns + "Data"
    yield last, header(["ClassBridge"], ns) + text + end
    for start in range(0, b, 180):
        text = header([last], ns)
        for j in range(start, min(start+180, b), 30):
            text += f"theorem input{j} : run good {j} {min(30,b-j)} = true := by decide +kernel\n"
        last = ns + f"In{start}"
        yield last, text + end
    for start in range(b, len(db), 440):
        text = header([last], ns) + steps(start, min(start+440, len(db)), proof, b)
        last = ns + f"Pf{start}"
        yield last, text + end
    text = header([last], ns) + contradiction(b, len(db))
    text += """theorem inputs : ∀ i < """ + str(b) + """, good i = true := by
  have h : ∀ i < 0, good i = true := by simp
"""
    for j in range(0, b, 30):
        text += f"  have h := advance h input{j}\n"
    text += f"""  exact h
open scoped Classical in
theorem cover (G : SimpleGraph (Fin {n})) (hg : G.IsRegularOfDegree 3) :
    ∃ i < {len(records)}, Nonempty (G ≃g decode {n} (rep i)) :=
  Catalog.classify (src := src) unsat inputs G hg
"""
    yield ns, text + end


def lookup(cs, lo, hi):
    if hi == lo + 1:
        return str(cs[lo])
    mid = (lo + hi) // 2
    return f'(if k < {mid} then {lookup(cs, lo, mid)} else {lookup(cs, mid, hi)})'


def bounds(n, records):
    """Chain imports and bound the amount of tree data per module."""
    trees = [designs.build(r) for r in records]
    imports = [f"Basis{n}", "Bound"]
    i = 0
    while i < len(trees):
        name = f"Designs{n}At{i}"
        text = header(imports, f"Tests{n}") + "open Garcia.Census\n"
        cost = 0
        while i < len(trees):
            cs, tree = trees[i]
            if cost and cost + len(tree) > 18500:
                break
            cost += len(tree)
            threshold = dict(winner=77, other=78, square=7*n)[records[i]['kind']]
            text += f"""private def c{i} (k : ℕ) : List (Fin {n}) := {lookup(cs, 0, len(cs))}
private def t{i} : Tree {n} := {tree}
theorem b{i} : Bound {n} (Basis{n}.rep {i}) {threshold} :=
  cert (k := {len(cs)}) c{i} t{i} (by decide +kernel) (by decide +kernel)
"""
            i += 1
        yield name, text + f"end Garcia.Tests{n}\n"
        imports = [name]
    yield f"Complete{n}", complete(n, records, name)


def complete(n, records, last):
    text = f"""module
public import {PREFIX}Outcome
public import {PREFIX}{last}
public section
namespace Garcia.Tests{n}
open SimpleGraph Garcia.Census Gadget Basis{n}
set_option maxHeartbeats 1200000
"""
    for i, record in enumerate(records):
        if record['kind'] == 'square':
            continue
        text += f'private theorem clear{i} : Clear (rep {i}) {n} := by unfold Clear; decide +kernel\n'
        if record['kind'] == 'winner':
            f = list(graphs.iso(record['graph'], graphs.exoo()))
            inv = [f.index(x) for x in range(n)]
            text += f"""private def equiv : decode 12 (rep {i}) ≃g Exoo.B := by
  let f : Fin 12 → Fin 12 := !{f}
  let g : Fin 12 → Fin 12 := !{inv}
  have e : ∀ x y, f y ∈ Exoo.nbr (f x) ↔ (decode 12 (rep {i})).Adj x y := by unfold f; decide +kernel
  exact ⟨⟨f,g,by intro x; exact (show ∀ i, g (f i) = i by unfold f g; decide) x,
      by intro x; exact (show ∀ i, f (g i) = i by unfold f g; decide) x⟩,fun {{x y}} => e x y⟩
"""
    text += f"""theorem complete : ∀ i < {len(records)}, Outcome (decode {n} (rep i)) := by
  have h : ∀ i < 0, Outcome (decode {n} (rep i)) := by simp
"""
    for i, record in enumerate(records):
        rule = dict(square=f'excluded b{i}', other=f'other b{i} clear{i}',
                    winner=f'winner b{i} clear{i} equiv')[record['kind']]
        text += f'  have h := allBelow h ({rule})\n'
    return text + f'  exact h\nend Garcia.Tests{n}\n'
