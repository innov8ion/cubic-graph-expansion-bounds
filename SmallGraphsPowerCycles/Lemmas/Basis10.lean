module
public import SmallGraphsPowerCycles.Lemmas.Basis10Pf1100
@[expose] public section
namespace Garcia.Basis10
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem unsat : Refuted db 660 := by
  apply refuted (len := 1190) _ (by decide +kernel)
  intro a ha h
  have h := batch_sound ha h valid660
  have h := batch_sound ha h valid715
  have h := batch_sound ha h valid770
  have h := batch_sound ha h valid825
  have h := batch_sound ha h valid880
  have h := batch_sound ha h valid935
  have h := batch_sound ha h valid990
  have h := batch_sound ha h valid1045
  have h := batch_sound ha h valid1100
  have h := batch_sound ha h valid1155
  exact h
theorem inputs : ∀ i < 660, good i = true := by
  have h : ∀ i < 0, good i = true := by simp
  have h := advance h input0
  have h := advance h input30
  have h := advance h input60
  have h := advance h input90
  have h := advance h input120
  have h := advance h input150
  have h := advance h input180
  have h := advance h input210
  have h := advance h input240
  have h := advance h input270
  have h := advance h input300
  have h := advance h input330
  have h := advance h input360
  have h := advance h input390
  have h := advance h input420
  have h := advance h input450
  have h := advance h input480
  have h := advance h input510
  have h := advance h input540
  have h := advance h input570
  have h := advance h input600
  have h := advance h input630
  exact h
open scoped Classical in
theorem cover (G : SimpleGraph (Fin 10)) (hg : G.IsRegularOfDegree 3) :
    ∃ i < 21, Nonempty (G ≃g decode 10 (rep i)) :=
  Catalog.classify (src := src) unsat inputs G hg
end Garcia.Basis10
