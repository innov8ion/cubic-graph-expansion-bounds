module
public import SmallGraphsPowerCycles.Lemmas.Basis12In360
@[expose] public section
namespace Garcia.Basis12
open TinyRup Garcia.Gadget Garcia.Catalog
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000
theorem input540 : run good 540 30 = true := by decide +kernel
theorem input570 : run good 570 30 = true := by decide +kernel
theorem input600 : run good 600 30 = true := by decide +kernel
theorem input630 : run good 630 30 = true := by decide +kernel
theorem input660 : run good 660 30 = true := by decide +kernel
theorem input690 : run good 690 30 = true := by decide +kernel
end Garcia.Basis12
