module
public import SmallGraphsPowerCycles.Lemmas.Outcome
public import SmallGraphsPowerCycles.Lemmas.Designs6At0
public section
namespace Garcia.Tests6
open SimpleGraph Garcia.Census Gadget Basis6
set_option maxHeartbeats 1200000
theorem complete : ∀ i < 2, Outcome (decode 6 (rep i)) := by
  have h : ∀ i < 0, Outcome (decode 6 (rep i)) := by simp
  have h := allBelow h (excluded b0)
  have h := allBelow h (excluded b1)
  exact h
end Garcia.Tests6
