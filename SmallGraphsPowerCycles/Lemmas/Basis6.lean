module
public import SmallGraphsPowerCycles.Lemmas.Basis6Pf35
@[expose] public section
namespace Garcia.Basis6
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem unsat : Refuted db 35 := by
  apply refuted (len := 48) _ (by decide +kernel)
  intro a ha h
  have h := batch_sound ha h valid35
  exact h
theorem inputs : ∀ i < 35, good i = true := by
  have h : ∀ i < 0, good i = true := by simp
  have h := advance h input0
  have h := advance h input30
  exact h
open scoped Classical in
theorem cover (G : SimpleGraph (Fin 6)) (hg : G.IsRegularOfDegree 3) :
    ∃ i < 2, Nonempty (G ≃g decode 6 (rep i)) :=
  Catalog.classify (src := src) unsat inputs G hg
end Garcia.Basis6
