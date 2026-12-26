module
public import SmallGraphsPowerCycles.Lemmas.ClassBridge
@[expose] public section
namespace Garcia.Basis4
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
def db (x : Nat) : Nat :=
  let i := Nat.sub x 0
  let _j := Nat.div i 32
  let block := 69127311010877108930174139857307710395955837751308169856271253504
  Nat.mod (Nat.shiftRight block (Nat.mul 32 (Nat.mod i 32))) 4294967296
def src (x : Nat) : Nat :=
  let i := Nat.sub x 0
  let _j := Nat.div i 56
  let block := 90368446682777577926922520204643018863939406351175459928386850714624232572900250555690099659664245487218219484484371268622126719062152680405890548128649594223440698690057522205867888868000913591143573680254751214717110304
  Nat.mod (Nat.shiftRight block (Nat.mul 105 (Nat.mod i 56))) 40564819207303340847894502572032
def rep (x : Nat) : Nat :=
  let i := Nat.sub x 0
  let _j := Nat.div i 32
  let block := 31710
  Nat.mod (Nat.shiftRight block (Nat.mul 16 (Nat.mod i 32))) 65536
def good (i : ℕ) := valid 4 1 rep (src i) (db i)
end Garcia.Basis4
