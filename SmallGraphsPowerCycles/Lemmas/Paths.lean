module
public import SmallGraphsPowerCycles.Defs
/-! Path and tour notation used only inside the proofs. -/
public section
namespace SmallGraphsPowerCycles
open SimpleGraph SimpleGraph.Walk

@[expose] def seven : SimpleGraph (Fin 7) :=
  .fromRel fun a b => (a,b) ∈ ([(1,3),(3,4),(4,2),(5,1),(2,6),(3,5),(5,0),(0,6),(6,4)] :
    List (Fin 7 × Fin 7))

@[expose] def hasPathLength {V : Type} (G : SimpleGraph V) (x y : V) (n : ℕ) : Prop :=
  ∃ p : G.Walk x y, p.IsPath ∧ p.length = n

section
variable {V W : Type} (B : SimpleGraph V) (H : V → SimpleGraph W) (portAt : V → V → W)

variable {B}

/-- For a base walk, choose one simple internal path per visit,
including both ends. Add one per base edge and the chosen path lengths. -/
@[expose] def pathSum {x y : V} (q : B.Walk x y) (a b : W) (n : ℕ) : Prop :=
  match q with
  | @nil _ _ u => ∃ r : (H u).Walk a b, r.IsPath ∧ n = r.length
  | @cons _ _ u v _ _ q' =>
    ∃ r : (H u).Walk a (portAt u v), r.IsPath ∧
      ∃ m, pathSum q' (portAt v u) b m ∧ n = r.length + 1 + m

variable (B)

/-- A base cycle is cut at its first edge y–x. The remaining simple path
visits each copy on this cycle once, from the incoming port at x to the outgoing port at y. -/
@[expose] def window (n : ℕ) : Prop :=
  ∃ (x y : V) (h : B.Adj y x) (q : B.Walk x y), (q.cons h).IsCycle ∧
    ∃ m, pathSum H portAt q (portAt x y) (portAt y x) m ∧ n = m + 1

end

section
variable {V : Type} {B : SimpleGraph V}
open scoped Classical

/-- List the incoming neighbour, centre and outgoing neighbour at each visit.
The arguments a and b supply the predecessor of the first vertex and the successor of the last. -/
@[expose] def turns {x y : V} (q : B.Walk x y) (a b : V) : List (V × V × V) :=
  match q with
  | @nil _ _ u => [(a,u,b)]
  | @cons _ _ u v _ _ q' => (a,u,v) :: turns q' u b

@[expose] def uCount (P : V → V → Fin 15) (ts : List (V × V × V)) : ℕ :=
  (ts.map fun t => if P t.2.1 t.1 = 14 ∨ P t.2.1 t.2.2 = 14 then 1 else 0).sum

/-- An oriented tour records the two neighbours on each visit of a simple
base cycle. The same cycle may have different choices of starting point. -/
@[expose] def Tour (B : SimpleGraph V) (l : ℕ) (ts : List (V × V × V)) : Prop :=
  ∃ (x y : V) (h : B.Adj y x) (q : B.Walk x y), (q.cons h).IsCycle ∧
    q.length + 1 = l ∧ ts = turns q y x

end
end SmallGraphsPowerCycles
