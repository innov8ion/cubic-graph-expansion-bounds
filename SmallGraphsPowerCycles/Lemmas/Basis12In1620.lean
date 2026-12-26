module
public import SmallGraphsPowerCycles.Lemmas.Basis12In1440
@[expose] public section
namespace Garcia.Basis12
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem input1620 : run good 1620 30 = true := by decide +kernel
theorem input1650 : run good 1650 30 = true := by decide +kernel
theorem input1680 : run good 1680 30 = true := by decide +kernel
theorem input1710 : run good 1710 30 = true := by decide +kernel
theorem input1740 : run good 1740 30 = true := by decide +kernel
theorem input1770 : run good 1770 30 = true := by decide +kernel
end Garcia.Basis12
