module
public import SmallGraphsPowerCycles.Lemmas.Basis12In900
@[expose] public section
namespace Garcia.Basis12
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem input1080 : run good 1080 30 = true := by decide +kernel
theorem input1110 : run good 1110 30 = true := by decide +kernel
theorem input1140 : run good 1140 30 = true := by decide +kernel
theorem input1170 : run good 1170 30 = true := by decide +kernel
theorem input1200 : run good 1200 30 = true := by decide +kernel
theorem input1230 : run good 1230 30 = true := by decide +kernel
end Garcia.Basis12
