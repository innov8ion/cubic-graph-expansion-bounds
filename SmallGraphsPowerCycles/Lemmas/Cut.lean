module
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import SmallGraphsPowerCycles.Lemmas.VariableWindow
@[expose] public section
namespace Garcia
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles
open scoped Classical
variable {V : Type} [Fintype V]

theorem evenOrder (G : SimpleGraph V) (h : G.IsRegularOfDegree 3) :
    2 ∣ Fintype.card V := by
  have eq := G.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr (s₂ := Finset.univ) (g := fun _ => 3) rfl (fun v _ => h v)] at eq
  simp only [Finset.sum_const,Finset.card_univ,smul_eq_mul] at eq
  omega

end Garcia

namespace Garcia.Cut
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles
open scoped Classical
variable {V W : Type} [Fintype V] {B : SimpleGraph V}
  {H : V → SimpleGraph W} {P : V → V → W} {lo hi : Turn V → ℕ}

noncomputable def room (s : V → ℕ) (w : V) (t : Turn V) :=
  if s t.2.1 = 1 then 1 else if s t.2.1 = 3 then 2 else
  if s t.2.1 = 7 ∧ (w = t.1 ∨ w = t.2.2) then 3 else 4
def demand (n : ℕ) := if 16 ≤ n then 17 else if 8 ≤ n then 9 else if 4 ≤ n then 5 else 0
def Safe (B : SimpleGraph V) (H : V → SimpleGraph W) (P : V → V → W) :=
  ∀ n, n = 4 ∨ n = 8 ∨ n = 16 → ¬hasCycle (replaceGraph B H P) n

omit [Fintype V] in
theorem ordered (f g : Turn V → ℕ) (ts : List (Turn V)) (h : ∀ t ∈ ts, f t ≤ g t) :
    total f ts ≤ total g ts := by
  induction ts with
  | nil => exact le_rfl
  | cons a l ih =>
    rw [totalCons,totalCons]
    exact Nat.add_le_add (h a (by simp)) (ih fun t ht => h t (List.mem_cons_of_mem _ ht))
end Garcia.Cut
