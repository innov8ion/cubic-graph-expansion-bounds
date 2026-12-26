module
public import SmallGraphsPowerCycles.Lemmas.Basis10Data
@[expose] public section
namespace Garcia.Basis10
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem input0 : run good 0 30 = true := by decide +kernel
theorem input30 : run good 30 30 = true := by decide +kernel
theorem input60 : run good 60 30 = true := by decide +kernel
theorem input90 : run good 90 30 = true := by decide +kernel
theorem input120 : run good 120 30 = true := by decide +kernel
theorem input150 : run good 150 30 = true := by decide +kernel
end Garcia.Basis10
