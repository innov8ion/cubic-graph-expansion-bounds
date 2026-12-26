module
public import SmallGraphsPowerCycles.Lemmas.Basis10In0
@[expose] public section
namespace Garcia.Basis10
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem input180 : run good 180 30 = true := by decide +kernel
theorem input210 : run good 210 30 = true := by decide +kernel
theorem input240 : run good 240 30 = true := by decide +kernel
theorem input270 : run good 270 30 = true := by decide +kernel
theorem input300 : run good 300 30 = true := by decide +kernel
theorem input330 : run good 330 30 = true := by decide +kernel
end Garcia.Basis10
