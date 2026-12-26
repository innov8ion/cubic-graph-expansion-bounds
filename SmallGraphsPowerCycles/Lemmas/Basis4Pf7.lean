module
public import SmallGraphsPowerCycles.Lemmas.Basis4In0
@[expose] public section
namespace Garcia.Basis4
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
def pf7 (x : Nat) : Nat :=
  let i := Nat.sub x 7
  let _j := Nat.div i 35
  let block := 11656013355618368083147250919829070419985314206982877083428878004937722623171613556742
  Nat.mod (Nat.shiftRight block (Nat.mul 283 (Nat.mod i 35))) 15541351137805832567355695254588151253139254712417116170014499277911234281641667985408
theorem valid7 : batch db pf7 7 1 = true := by decide +kernel
end Garcia.Basis4
