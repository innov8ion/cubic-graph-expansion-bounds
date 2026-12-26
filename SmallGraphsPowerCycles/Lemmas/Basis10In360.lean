module
public import SmallGraphsPowerCycles.Lemmas.Basis10In180
@[expose] public section
namespace Garcia.Basis10
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem input360 : run good 360 30 = true := by decide +kernel
theorem input390 : run good 390 30 = true := by decide +kernel
theorem input420 : run good 420 30 = true := by decide +kernel
theorem input450 : run good 450 30 = true := by decide +kernel
theorem input480 : run good 480 30 = true := by decide +kernel
theorem input510 : run good 510 30 = true := by decide +kernel
end Garcia.Basis10
