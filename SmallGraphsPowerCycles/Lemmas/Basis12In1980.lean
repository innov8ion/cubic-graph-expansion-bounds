module
public import SmallGraphsPowerCycles.Lemmas.Basis12In1800
@[expose] public section
namespace Garcia.Basis12
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem input1980 : run good 1980 30 = true := by decide +kernel
theorem input2010 : run good 2010 30 = true := by decide +kernel
theorem input2040 : run good 2040 30 = true := by decide +kernel
theorem input2070 : run good 2070 30 = true := by decide +kernel
theorem input2100 : run good 2100 30 = true := by decide +kernel
theorem input2130 : run good 2130 30 = true := by decide +kernel
end Garcia.Basis12
