module

public import SmallGraphsPowerCycles.Defs

public section
namespace SmallGraphsPowerCycles
open SimpleGraph
open scoped Classical

-- The two minima include attainment. The girth and uniqueness statements
-- also contain their own witnesses. For the two degree profiles, take two
-- disjoint copies of K₄ and subdivide edge 4–5 in one of them.
private def sample (n : ℕ) (x y : Fin n) : Prop :=
  (x.val < 4 ∧ y.val < 4) ∨
  (4 ≤ x.val ∧ x.val < 8 ∧ 4 ≤ y.val ∧ y.val < 8 ∧
    ¬(x.val = 4 ∧ y.val = 5) ∧ ¬(x.val = 5 ∧ y.val = 4)) ∨
  (x.val = 4 ∧ y.val = 8) ∨ (8 ≤ x.val ∧ y.val = x.val + 1) ∨
  (x.val + 1 = n ∧ y.val = 5)

private instance (n : ℕ) (x y : Fin n) : Decidable (sample n x y) := by
  unfold sample
  infer_instance

private theorem degrees (n : ℕ) (G : SimpleGraph (Fin n))
    (hg : G = .fromRel (sample n)) (T : Finset (Fin n))
    (h : ∀ x : Fin n, (Finset.univ.filter fun y =>
      x ≠ y ∧ (sample n x y ∨ sample n y x)).card = if x ∈ T then 2 else 3) :
    ∀ x, G.degree x = if x ∈ T then 2 else 3 := by
  intro x
  rw [← card_neighborFinset_eq_degree, ← h x]
  congr 1
  ext y
  simp [hg, SimpleGraph.fromRel_adj]

/-- Subdividing 4–5 by 8 and 9 gives adjacent terminals at order ten. -/
theorem twoSanity :
    ∃ (G : SimpleGraph (Fin 10)) (T : Finset (Fin 10)),
      Fintype.card (Fin 10) = 10 ∧ T.card = 2 ∧
      ∀ v, G.degree v = if v ∈ T then 2 else 3 :=
  ⟨.fromRel (sample 10), {8,9}, by decide, by decide, degrees 10 _ rfl {8,9} (by decide +kernel)⟩

/-- Subdividing 4–5 by 8, 9 and 10 gives three terminals at order eleven. -/
theorem threeSanity :
    ∃ (G : SimpleGraph (Fin 11)) (T : Finset (Fin 11)),
      Fintype.card (Fin 11) = 11 ∧ T.card = 3 ∧
      ∀ v, G.degree v = if v ∈ T then 2 else 3 :=
  ⟨.fromRel (sample 11), {8,9,10}, by decide, by decide, degrees 11 _ rfl {8,9,10} (by decide +kernel)⟩

end SmallGraphsPowerCycles
