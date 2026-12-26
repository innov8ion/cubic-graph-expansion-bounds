module
public import SmallGraphsPowerCycles.Lemmas.Outcome
public import SmallGraphsPowerCycles.Lemmas.Designs10At20
public section
namespace Garcia.Tests10
open SimpleGraph Garcia.Census Gadget Basis10
set_option maxHeartbeats 1200000
private theorem clear18 : Clear (rep 18) 10 := by unfold Clear; decide +kernel
private theorem clear19 : Clear (rep 19) 10 := by unfold Clear; decide +kernel
private theorem clear20 : Clear (rep 20) 10 := by unfold Clear; decide +kernel
theorem complete : ∀ i < 21, Outcome (decode 10 (rep i)) := by
  have h : ∀ i < 0, Outcome (decode 10 (rep i)) := by simp
  have h := allBelow h (excluded b0)
  have h := allBelow h (excluded b1)
  have h := allBelow h (excluded b2)
  have h := allBelow h (excluded b3)
  have h := allBelow h (excluded b4)
  have h := allBelow h (excluded b5)
  have h := allBelow h (excluded b6)
  have h := allBelow h (excluded b7)
  have h := allBelow h (excluded b8)
  have h := allBelow h (excluded b9)
  have h := allBelow h (excluded b10)
  have h := allBelow h (excluded b11)
  have h := allBelow h (excluded b12)
  have h := allBelow h (excluded b13)
  have h := allBelow h (excluded b14)
  have h := allBelow h (excluded b15)
  have h := allBelow h (excluded b16)
  have h := allBelow h (excluded b17)
  have h := allBelow h (other b18 clear18)
  have h := allBelow h (other b19 clear19)
  have h := allBelow h (other b20 clear20)
  exact h
end Garcia.Tests10
