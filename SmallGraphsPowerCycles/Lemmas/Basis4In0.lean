module
public import SmallGraphsPowerCycles.Lemmas.Basis4Data
@[expose] public section
namespace Garcia.Basis4
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem input0 : run good 0 7 = true := by decide +kernel
end Garcia.Basis4
