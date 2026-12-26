module
public import SmallGraphsPowerCycles.Lemmas.Basis12In1980
@[expose] public section
namespace Garcia.Basis12
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem input2160 : run good 2160 30 = true := by decide +kernel
theorem input2190 : run good 2190 30 = true := by decide +kernel
theorem input2220 : run good 2220 30 = true := by decide +kernel
theorem input2250 : run good 2250 30 = true := by decide +kernel
theorem input2280 : run good 2280 30 = true := by decide +kernel
theorem input2310 : run good 2310 30 = true := by decide +kernel
end Garcia.Basis12
