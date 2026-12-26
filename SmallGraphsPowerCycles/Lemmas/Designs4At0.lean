module
public import SmallGraphsPowerCycles.Lemmas.Basis4
public import SmallGraphsPowerCycles.Lemmas.Bound
@[expose] public section
namespace Garcia.Tests4
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
open Garcia.Census
private def c0 (k : ℕ) : List (Fin 4) := (if k < 1 then [0, 1, 2, 3] else (if k < 2 then [0, 1, 3] else [0, 1, 2]))
private def t0 : Tree 4 := (.split 0 (.split 1 (.split 2 (.split 3 (.hit 0) (.hit 1) (.hit 0)) (.hit 2) (.hit 2)) (.split 2 (.hit 2) (.split 3 (.hit 0) (.hit 0) (.hit 1)) (.hit 2)) (.split 2 (.hit 2) (.hit 2) (.hit 0))) (.split 1 (.split 2 (.hit 2) (.split 3 (.hit 0) (.hit 0) (.hit 1)) (.hit 2)) (.split 2 (.split 3 (.hit 0) (.hit 0) (.hit 1)) (.hit 2) (.hit 2)) (.split 2 (.hit 2) (.hit 2) (.hit 0))) (.split 1 (.split 2 (.hit 2) (.hit 2) (.hit 0)) (.split 2 (.hit 2) (.hit 2) (.hit 0)) (.hit 0)))
theorem b0 : Bound 4 (Basis4.rep 0) 28 :=
  cert (k := 3) c0 t0 (by decide +kernel) (by decide +kernel)
end Garcia.Tests4
