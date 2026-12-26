module

public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace SmallGraphsPowerCycles

/-- Existence of a simple cycle of the given edge length. -/
def hasCycle {V : Type} (G : SimpleGraph V) (n : ℕ) : Prop :=
  ∃ (x : V) (p : G.Walk x x), p.IsCycle ∧ p.length = n

open SimpleGraph SimpleGraph.Walk

/-- Section 3. Within each copy of H₇ the order is u,v,w,a,b,c,d.
Copy A uses 0–6, B uses 7–13, and z is 14. The last three edges join them. -/
def inside : List (Fin 15 × Fin 15) :=
  [(1,3),(3,4),(4,2),(5,1),(2,6),(3,5),(5,0),(0,6),(6,4),
   (8,10),(10,11),(11,9),(12,8),(9,13),(10,12),(12,7),(7,13),(13,11),
   (1,8),(2,14),(14,9)]

def fifteen : SimpleGraph (Fin 15) :=
  .fromRel fun a b => (a,b) ∈ inside

section
variable {V W : Type} (B : SimpleGraph V) (H : V → SimpleGraph W) (portAt : V → V → W)

/-- One edge per base edge, joining the specified vertices of the two copies.
Different gadgets may use the same label type by leaving unused labels isolated. -/
def replaceGraph : SimpleGraph (V × W) where
  Adj x y := (x.1 = y.1 ∧ (H x.1).Adj x.2 y.2) ∨
    (B.Adj x.1 y.1 ∧ x.2 = portAt x.1 y.1 ∧ y.2 = portAt y.1 x.1)
  symm := by
    constructor
    rintro ⟨x,a⟩ ⟨y,b⟩ h
    change (x = y ∧ (H x).Adj a b) ∨ _ at h
    rcases h with ⟨rfl,h⟩ | ⟨h,h1,h2⟩
    · exact .inl ⟨rfl,h.symm⟩
    · exact .inr ⟨h.symm,h2,h1⟩
  loopless := by
    constructor
    rintro x (⟨_,h⟩ | ⟨h,_⟩) <;> exact h.ne rfl

end

/-- Each neighbour gets a distinct H₁₅ terminal, with u = 14, v = 7 and w = 0. -/
def Wiring {V : Type} (B : SimpleGraph V) (P : V → V → Fin 15) : Prop :=
  ∀ x, Set.BijOn (P x) (B.neighborSet x) ({14,7,0} : Set (Fin 15))

open scoped Classical in
/-- The graph is cubic and has no cycle of length 2^m for 0 ≤ m ≤ k.
The vertex type fixes its order. -/
def Avoids {U : Type} [Fintype U] (G : SimpleGraph U) (k : ℕ) : Prop :=
  G.IsRegularOfDegree 3 ∧ ∀ m : ℕ, m ≤ k → ¬ hasCycle G (2^m)

end SmallGraphsPowerCycles

namespace Garcia
open SimpleGraph SmallGraphsPowerCycles

/-- At each vertex any bijection onto the three labels is allowed.
A bare vertex merges these labels only when the edges are attached. -/
def Wire7 {V : Type} (B : SimpleGraph V) (P : V → V → Fin 7) : Prop :=
  ∀ x, Set.BijOn (P x) (B.neighborSet x) ({0,1,2} : Set (Fin 7))

namespace Gadget
/-- H₇ has the same numbering as the first copy in H₁₅. H₇′ has a common
neighbour 3 of its terminals and a triangle on 4, 5 and 6. -/
def sevenList : List (Fin 7 × Fin 7) :=
  [(1,3),(3,4),(4,2),(5,1),(2,6),(3,5),(5,0),(0,6),(6,4)]
def primeEdges : List (Fin 7 × Fin 7) :=
  [(0, 3), (0, 4), (1, 3), (1, 5), (2, 3), (2, 6), (4, 5), (4, 6), (5, 6)]
end Gadget

namespace Library
/-- 0 is bare, 1 is a triangle, 2 is H₇ and 3 is H₇′. -/
abbrev K := Fin 4
def edges (k : K) : List (Fin 7 × Fin 7) :=
  if k = 0 then [] else if k = 1 then [(0,1),(1,2),(2,0)] else
    if k = 2 then Gadget.sevenList else Gadget.primeEdges
def graph (k : K) : SimpleGraph (Fin 7) := .fromRel fun a b => (a,b) ∈ edges k
def size (k : K) := if k = 0 then 1 else if k = 1 then 3 else 7
def socket (k : K) (a : Fin 7) : Fin 7 := if k = 0 then 0 else a
def atPort {V : Type} (d : V → K) (P : V → V → Fin 7) (x y : V) := socket (d x) (P x y)
end Library

namespace Census
open Library
section
variable {V : Type} (B : SimpleGraph V) (d : V → K) (P : V → V → Fin 7)
/-- Discard the unused labels. Only the vertices in this set count. -/
def live : Set (V × Fin 7) := {v | v.2.val < size (d v.1)}
instance liveDec : DecidablePred (fun v => v ∈ live d) := fun v =>
  inferInstanceAs (Decidable (v.2.val < size (d v.1)))
def padded := replaceGraph B (graph ∘ d) (atPort d P)
def expand := (padded B d P).induce (live d)
end
def safe {W : Type} (G : SimpleGraph W) :=
  ¬hasCycle G 4 ∧ ¬hasCycle G 8 ∧ ¬hasCycle G 16

open scoped Classical in
/-- Possible expanded orders with the §6 library on nonempty cubic bases
of order at most twelve. The base may contain squares. -/
def attainable (m : ℕ) := ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V)
    (B : SimpleGraph V) (d : V → K) (P : V → V → Fin 7),
    Fintype.card V ≤ 12 ∧ B.IsRegularOfDegree 3 ∧ Wire7 B P ∧
    Fintype.card (live d) = m ∧ safe (expand B d P)
end Census

namespace SquareMinimum
open Census Library
open scoped Classical
/-- Base orders with a square and some successful §6 expansion.
The expansion may have any order. A square need not be induced. -/
def possible (n : ℕ) := ∃ (V : Type) (_ : Fintype V) (B : SimpleGraph V)
    (d : V → K) (P : V → V → Fin 7),
    Fintype.card V = n ∧ B.IsRegularOfDegree 3 ∧ hasCycle B 4 ∧ Wire7 B P ∧
      safe (expand B d P)
end SquareMinimum

namespace Pet
/-- The Petersen graph with spokes and steps 1 and 2 modulo five. -/
abbrev V := Bool × Fin 5
def link (x y : V) : Prop :=
  (x.1 ≠ y.1 ∧ x.2 = y.2) ∨
  (x.1 = y.1 ∧ (y.2 = x.2 + (if x.1 then 1 else 2) ∨ x.2 = y.2 + (if x.1 then 1 else 2)))
instance (x y : V) : Decidable (link x y) := by unfold link; infer_instance
def G : SimpleGraph V where
  Adj := link
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩
end Pet

namespace Exoo
/-- The three columns give the neighbours of each vertex of the labelled base. -/
abbrev V := Fin 12
abbrev U := V → V
def left : V → V := ![1, 0, 1, 2, 3, 7, 1, 2, 3, 4, 0, 0]
def mid : V → V := ![10, 2, 3, 4, 9, 8, 8, 5, 5, 6, 4, 5]
def right : V → V := ![11, 6, 7, 8, 10, 11, 9, 9, 6, 7, 11, 10]
def nbr (x : V) := [left x,mid x,right x]
def B : SimpleGraph V where
  Adj x y := y ∈ nbr x
  symm := ⟨fun {x y} h => (show ∀ a : V, ∀ b ∈ nbr a, a ∈ nbr b by decide) x y h⟩
  loopless := ⟨show ∀ x, x ∉ nbr x by decide⟩

def prt (u : U) (x y : V) : Fin 7 :=
  if x = 0 ∨ u x = y then 0 else if y = left x ∨ (u x = left x ∧ y = mid x) then 1 else 2
/-- One choice of the neighbour at port 0 at each non-bare vertex. -/
def selected : U := ![0, 0, 1, 4, 9, 8, 1, 5, 3, 7, 4, 5]
end Exoo

namespace Census
open Library Exoo
/-- One particular design and wiring for the attainment clause only. -/
def design (x : Exoo.V) : K := if x = 0 then 0 else 2
def layout (x y : Exoo.V) : Fin 7 :=
  if x = 0 then (if y = 1 then 0 else if y = 10 then 1 else 2)
  else prt selected x y

/-- Collapse a triangle to one Petersen vertex, with singleton fibres elsewhere
and exactly one link for each Petersen edge. Cubicity is stated separately. -/
def SplitPetersen {W : Type} [Fintype W] (B : SimpleGraph W) : Prop :=
  ∃ (r : Pet.V) (p : W → Pet.V),
    (∀ i, (Finset.univ.filter fun v => p v = i).card = if i = r then 3 else 1) ∧
    (∀ x y, p x = p y → (B.Adj x y ↔ x ≠ y)) ∧
    (∀ i j, i ≠ j → (Pet.G.Adj i j ↔ ∃ x y, p x = i ∧ p y = j ∧ B.Adj x y)) ∧
    (∀ x y z w, p x ≠ p y → p x = p z → p y = p w → B.Adj x y → B.Adj z w → x = z ∧ y = w)
end Census
end Garcia

namespace SmallGraphsPowerCycles
open SimpleGraph Garcia Garcia.Library Garcia.Census
open scoped Classical

/-- In the §6 library, 14 is the least possible order of a finite simple cubic base
containing a square that admits an expansion avoiding 4, 8 and 16. -/
theorem squareMinimum : IsLeast {n | SquareMinimum.possible n} 14 := by
  sorry

/-- For a finite simple cubic base with bijective H₁₅ wiring, if the expansion
avoids 4-, 8-, 16-, 32- and 64-cycles then every base cycle has length at least 11.
Some such base of girth 11 admits such a wiring. -/
theorem sharpGirth :
    (∀ (V : Type) [Fintype V] (B : SimpleGraph V) (P : V → V → Fin 15),
      B.IsRegularOfDegree 3 → Wiring B P →
      (∀ m : ℕ, m ≤ 6 → ¬hasCycle (replaceGraph B (fun _ => fifteen) P) (2^m)) →
      ∀ x (q : B.Walk x x), q.IsCycle → 11 ≤ q.length) ∧
    (∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (P : W → W → Fin 15),
      G.IsRegularOfDegree 3 ∧ hasCycle G 11 ∧
      (∀ x (q : G.Walk x x), q.IsCycle → 11 ≤ q.length) ∧
      Wiring G P ∧ Avoids (replaceGraph G (fun _ => fifteen) P) 6) := by
  sorry

/-- Among §6 expansions avoiding 4-, 8- and 16-cycles on nonempty simple cubic
bases of order at most 12, the minimum expanded order is 78, with no girth restriction. -/
theorem optimum : IsLeast {m | attainable m} 78 := by
  sorry

/-- The displayed §6 expansion is cubic on 78 vertices and avoids 4-, 8- and
16-cycles. Every nonempty simple cubic base of order at most 12 admitting a §6
expansion of that size with those exclusions is isomorphic to this split Petersen base. -/
theorem uniqueBase :
    SplitPetersen Exoo.B ∧ Exoo.B.IsRegularOfDegree 3 ∧ Wire7 Exoo.B layout ∧
    (expand Exoo.B design layout).IsRegularOfDegree 3 ∧
    Fintype.card (live design) = 78 ∧ safe (expand Exoo.B design layout) ∧
    ∀ (V : Type) [Fintype V] [Nonempty V] (B : SimpleGraph V)
      (d : V → K) (P : V → V → Fin 7),
      Fintype.card V ≤ 12 → B.IsRegularOfDegree 3 → Wire7 B P →
      safe (expand B d P) → Fintype.card (live d) = 78 → Nonempty (B ≃g Exoo.B) := by
  sorry

/-- Two vertices of degree two, with all other degrees three. -/
theorem twoTerminals {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 10) (T : Finset V) (ht : T.card = 2)
    (hd : ∀ v, G.degree v = if v ∈ T then 2 else 3) :
    hasCycle G 4 ∨ hasCycle G 8 := by
  sorry

/-- Three vertices of degree two, with all other degrees three. -/
theorem threeTerminals {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 11) (T : Finset V) (ht : T.card = 3)
    (hd : ∀ v, G.degree v = if v ∈ T then 2 else 3) :
    hasCycle G 4 ∨ hasCycle G 8 := by
  sorry

end SmallGraphsPowerCycles
