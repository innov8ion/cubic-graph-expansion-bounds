module
public import SmallGraphsPowerCycles.Lemmas.Basis12In2160
@[expose] public section
namespace Garcia.Basis12
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem input2340 : run good 2340 30 = true := by decide +kernel
theorem input2370 : run good 2370 30 = true := by decide +kernel
theorem input2400 : run good 2400 30 = true := by decide +kernel
theorem input2430 : run good 2430 30 = true := by decide +kernel
theorem input2460 : run good 2460 30 = true := by decide +kernel
theorem input2490 : run good 2490 30 = true := by decide +kernel
end Garcia.Basis12
