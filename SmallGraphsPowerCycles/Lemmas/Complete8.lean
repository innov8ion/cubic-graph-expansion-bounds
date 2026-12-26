module
public import SmallGraphsPowerCycles.Lemmas.Outcome
public import SmallGraphsPowerCycles.Lemmas.Designs8At0
public section
namespace Garcia.Tests8
open SimpleGraph Garcia.Census Gadget Basis8
set_option maxHeartbeats 1200000
theorem complete : ∀ i < 6, Outcome (decode 8 (rep i)) := by
  have h : ∀ i < 0, Outcome (decode 8 (rep i)) := by simp
  have h := allBelow h (excluded b0)
  have h := allBelow h (excluded b1)
  have h := allBelow h (excluded b2)
  have h := allBelow h (excluded b3)
  have h := allBelow h (excluded b4)
  have h := allBelow h (excluded b5)
  exact h
end Garcia.Tests8
