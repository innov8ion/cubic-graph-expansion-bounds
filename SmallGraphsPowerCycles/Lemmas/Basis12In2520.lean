module
public import SmallGraphsPowerCycles.Lemmas.Basis12In2340
@[expose] public section
namespace Garcia.Basis12
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem input2520 : run good 2520 30 = true := by decide +kernel
theorem input2550 : run good 2550 30 = true := by decide +kernel
theorem input2580 : run good 2580 30 = true := by decide +kernel
theorem input2610 : run good 2610 30 = true := by decide +kernel
theorem input2640 : run good 2640 25 = true := by decide +kernel
end Garcia.Basis12
