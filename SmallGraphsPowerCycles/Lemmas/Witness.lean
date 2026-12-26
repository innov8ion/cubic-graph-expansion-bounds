module
public import SmallGraphsPowerCycles.Lemmas.Expansion
@[expose] public section
namespace Garcia.Census
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles Library
open Exoo
theorem wiring : Wire7 Exoo.B layout := by
  have full : ∀ x : Exoo.V, ∀ z : Fin 7, z = 0 ∨ z = 1 ∨ z = 2 →
      ∃ y : Exoo.V, y ∈ nbr x ∧ layout x y = z := by decide +kernel
  have image : ∀ x : Exoo.V, ∀ y ∈ nbr x,
      layout x y = 0 ∨ layout x y = 1 ∨ layout x y = 2 := by decide +kernel
  have inj : ∀ x : Exoo.V, ∀ y ∈ nbr x, ∀ z ∈ nbr x, layout x y = layout x z → y = z :=
    by decide +kernel
  intro x
  refine ⟨?_,fun y hy z hz => inj x y hy z hz,?_⟩
  · intro y hy; simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using image x y hy
  · intro z hz
    exact full x z (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hz)

theorem witness_eq : padded Exoo.B design layout = G selected := by
  have eq : graph ∘ design = H := by
    funext x
    by_cases hx : x = 0
    · subst x
      ext i j
      simp [Function.comp,design,graph,Library.edges,H,SimpleGraph.fromRel_adj]
    · simp only [Function.comp_apply,design,H,ite_eq_right hx]; rfl
  have e : atPort design layout = prt selected := by
    funext x y
    exact (show ∀ i j, atPort design layout i j = prt selected i j by decide +kernel) x y
  rw [padded,eq,e]; rfl

theorem attained : Fintype.card (live design) = 78 ∧ safe (expand Exoo.B design layout) := by
  constructor
  · rw [card_live]; decide +kernel
  have wk := positive.2
  have h (n : ℕ) (hn : Forbidden n) : ¬hasCycle (expand Exoo.B design layout) n := by
    rintro ⟨x,p,hp,rfl⟩
    let f : expand Exoo.B design layout →g padded Exoo.B design layout :=
      ⟨Subtype.val,fun a => a⟩
    have he : hasCycle (padded Exoo.B design layout) p.length :=
      ⟨_,p.map f,hp.map (show Function.Injective f from Subtype.val_injective),length_map ..⟩
    rw [witness_eq] at he
    exact wk _ hn he
  exact ⟨h 4 (.inl rfl),h 8 (.inr (.inl rfl)),h 16 (.inr (.inr rfl))⟩

def shrink (x : Exoo.V) : Pet.V :=
  if x.val < 5 then (true,⟨x.val%5,by omega⟩)
  else if x.val < 10 then (false,⟨x.val%5,by omega⟩) else (true,0)

set_option maxHeartbeats 1400000 in
theorem splitBase : SplitPetersen Exoo.B := by
  refine ⟨(true,0),shrink,?_,?_,?_,?_⟩
  · decide +kernel
  · change ∀ x y, shrink x = shrink y → (y ∈ nbr x ↔ x ≠ y)
    decide +kernel
  · change ∀ i j, i ≠ j → (Pet.link i j ↔ ∃ x y, shrink x = i ∧ shrink y = j ∧ y ∈ nbr x)
    decide +kernel
  · change ∀ x y z w, shrink x ≠ shrink y → shrink x = shrink z → shrink y = shrink w →
      y ∈ nbr x → w ∈ nbr z → x = z ∧ y = w
    decide +kernel
end Garcia.Census
