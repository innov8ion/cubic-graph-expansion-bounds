module
public import SmallGraphsPowerCycles.Lemmas.Basis6Data
@[expose] public section
namespace Garcia.Basis6
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem input0 : run good 0 30 = true := by decide +kernel
theorem input30 : run good 30 5 = true := by decide +kernel
end Garcia.Basis6
