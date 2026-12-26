module
public import SmallGraphsPowerCycles.Lemmas.Basis12In720
@[expose] public section
namespace Garcia.Basis12
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem input900 : run good 900 30 = true := by decide +kernel
theorem input930 : run good 930 30 = true := by decide +kernel
theorem input960 : run good 960 30 = true := by decide +kernel
theorem input990 : run good 990 30 = true := by decide +kernel
theorem input1020 : run good 1020 30 = true := by decide +kernel
theorem input1050 : run good 1050 30 = true := by decide +kernel
end Garcia.Basis12
