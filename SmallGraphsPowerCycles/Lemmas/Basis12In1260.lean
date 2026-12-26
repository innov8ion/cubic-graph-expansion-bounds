module
public import SmallGraphsPowerCycles.Lemmas.Basis12In1080
@[expose] public section
namespace Garcia.Basis12
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem input1260 : run good 1260 30 = true := by decide +kernel
theorem input1290 : run good 1290 30 = true := by decide +kernel
theorem input1320 : run good 1320 30 = true := by decide +kernel
theorem input1350 : run good 1350 30 = true := by decide +kernel
theorem input1380 : run good 1380 30 = true := by decide +kernel
theorem input1410 : run good 1410 30 = true := by decide +kernel
end Garcia.Basis12
