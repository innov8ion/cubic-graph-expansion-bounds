module
public import SmallGraphsPowerCycles.Lemmas.Basis8Pf158
@[expose] public section
namespace Garcia.Basis8
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem unsat : Refuted db 158 := by
  apply refuted (len := 219) _ (by decide +kernel)
  intro a ha h
  have h := batch_sound ha h valid158
  have h := batch_sound ha h valid213
  exact h
theorem inputs : ∀ i < 158, good i = true := by
  have h : ∀ i < 0, good i = true := by simp
  have h := advance h input0
  have h := advance h input30
  have h := advance h input60
  have h := advance h input90
  have h := advance h input120
  have h := advance h input150
  exact h
open scoped Classical in
theorem cover (G : SimpleGraph (Fin 8)) (hg : G.IsRegularOfDegree 3) :
    ∃ i < 6, Nonempty (G ≃g decode 8 (rep i)) :=
  Catalog.classify (src := src) unsat inputs G hg
end Garcia.Basis8
