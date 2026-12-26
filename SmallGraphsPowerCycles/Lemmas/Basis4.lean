module
public import SmallGraphsPowerCycles.Lemmas.Basis4Pf7
@[expose] public section
namespace Garcia.Basis4
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem unsat : Refuted db 7 := by
  apply refuted (len := 7) _ (by decide +kernel)
  intro a ha h
  have h := batch_sound ha h valid7
  exact h
theorem inputs : ∀ i < 7, good i = true := by
  have h : ∀ i < 0, good i = true := by simp
  have h := advance h input0
  exact h
open scoped Classical in
theorem cover (G : SimpleGraph (Fin 4)) (hg : G.IsRegularOfDegree 3) :
    ∃ i < 1, Nonempty (G ≃g decode 4 (rep i)) :=
  Catalog.classify (src := src) unsat inputs G hg
end Garcia.Basis4
