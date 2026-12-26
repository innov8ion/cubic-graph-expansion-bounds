module
public import SmallGraphsPowerCycles.Lemmas.Outcome
public import SmallGraphsPowerCycles.Lemmas.Designs4At0
public section
namespace Garcia.Tests4
open SimpleGraph Garcia.Census Gadget Basis4
set_option maxHeartbeats 1200000
theorem complete : ∀ i < 1, Outcome (decode 4 (rep i)) := by
  have h : ∀ i < 0, Outcome (decode 4 (rep i)) := by simp
  have h := allBelow h (excluded b0)
  exact h
end Garcia.Tests4
