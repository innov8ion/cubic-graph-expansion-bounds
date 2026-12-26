module
public import SmallGraphsPowerCycles.Lemmas.Basis12In1260
@[expose] public section
namespace Garcia.Basis12
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem input1440 : run good 1440 30 = true := by decide +kernel
theorem input1470 : run good 1470 30 = true := by decide +kernel
theorem input1500 : run good 1500 30 = true := by decide +kernel
theorem input1530 : run good 1530 30 = true := by decide +kernel
theorem input1560 : run good 1560 30 = true := by decide +kernel
theorem input1590 : run good 1590 30 = true := by decide +kernel
end Garcia.Basis12
