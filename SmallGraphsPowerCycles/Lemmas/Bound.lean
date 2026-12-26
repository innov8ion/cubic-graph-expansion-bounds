module
public import SmallGraphsPowerCycles.Lemmas.Tree
@[expose] public section
namespace Garcia.Census
open SimpleGraph SmallGraphsPowerCycles Gadget

def Bound (n a N : ℕ) := ∀ (b : Fin n → ℕ) u,
  Ready (decode n a) b u → N < ∑ x, b x

theorem cert {n a N k : ℕ} (cs : ℕ → List (Fin n)) (t : Tree n)
    (valid : (List.range k).all (fun i => real a (cs i)))
    (ok : check a N k cs t (fun _ => 0)) : Bound n a N := by
  intro b u h
  exact sound h (fun i hi => List.all_eq_true.mp valid i (List.mem_range.mpr hi))
    t _ (fun _ => .inl rfl) ok
end Garcia.Census
