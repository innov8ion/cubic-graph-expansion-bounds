module
public import SmallGraphsPowerCycles.Lemmas.Basis12In1620
@[expose] public section
namespace Garcia.Basis12
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem input1800 : run good 1800 30 = true := by decide +kernel
theorem input1830 : run good 1830 30 = true := by decide +kernel
theorem input1860 : run good 1860 30 = true := by decide +kernel
theorem input1890 : run good 1890 30 = true := by decide +kernel
theorem input1920 : run good 1920 30 = true := by decide +kernel
theorem input1950 : run good 1950 30 = true := by decide +kernel
end Garcia.Basis12
