module

public import SmallGraphsPowerCycles

public section

namespace SmallGraphsPowerCycles
open SimpleGraph Garcia Garcia.Library Garcia.Census
open scoped Classical

/-- In the §6 library, 14 is the least possible order of a finite simple cubic base
containing a square that admits an expansion avoiding 4, 8 and 16. -/
theorem squareMinimum : IsLeast {n | SquareMinimum.possible n} 14 := by
  exact Garcia.SquareMinimum.exactMinimum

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
  refine ⟨?_, Garcia.Sharp.counterexample⟩
  intro V _ B P hb hp h
  exact Garcia.girthNecessary hb hp ⟨wireCubic B P hp, h⟩

/-- Among §6 expansions avoiding 4-, 8- and 16-cycles on nonempty simple cubic
bases of order at most 12, the minimum expanded order is 78, with no girth restriction. -/
theorem optimum : IsLeast {m | attainable m} 78 := by
  exact Garcia.Census.optimum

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
  exact Garcia.Census.uniqueBase

/-- Two vertices of degree two, with all other degrees three. -/
theorem twoTerminals {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 10) (T : Finset V) (ht : T.card = 2)
    (hd : ∀ v, G.degree v = if v ∈ T then 2 else 3) :
    hasCycle G 4 ∨ hasCycle G 8 := by
  exact Garcia.Terminal.ten G hn T ht hd

/-- Three vertices of degree two, with all other degrees three. -/
theorem threeTerminals {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 11) (T : Finset V) (ht : T.card = 3)
    (hd : ∀ v, G.degree v = if v ∈ T then 2 else 3) :
    hasCycle G 4 ∨ hasCycle G 8 := by
  exact Garcia.Terminal.eleven G hn T ht hd

end SmallGraphsPowerCycles
