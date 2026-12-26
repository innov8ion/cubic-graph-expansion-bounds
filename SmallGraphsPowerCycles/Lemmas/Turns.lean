module
public import SmallGraphsPowerCycles.Lemmas.ClassBridge
public import SmallGraphsPowerCycles.Lemmas.Library
@[expose] public section
namespace Garcia.Census
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles Gadget
variable {n : ℕ} {V : Type}
def around (x : V) : V → List V → List (Turn V)
  | _, [] => []
  | a, [y] => [(a,y,x)]
  | a, y::z::l => (a,y,z)::around x y (z::l)

theorem around_eq {B : SimpleGraph V} {u v : V} (q : B.Walk u v) (a b : V) :
    around b a q.support = turns q a b := by
  induction q generalizing a with
  | nil => rfl
  | @cons i j k h p ih =>
    rw [support_cons,turns,← ih]
    cases p <;> rfl

def trace (c : List V) : List (Turn V) :=
  match c with
  | [] => []
  | a::l => around a ((a::l).getLast (by simp)) (a::l)
instance rel (a : ℕ) : DecidableRel (decode n a).Adj := fun x y =>
  inferInstanceAs (Decidable (x ≠ y ∧ (Catalog.bit a x y = true)))

def real (a : ℕ) (c : List (Fin n)) : Bool :=
  match c with
  | [] => false
  | x::xs => decide (3 ≤ (x::xs).length ∧ (x::xs).Nodup ∧
      (x::xs).IsChain (decode n a).Adj ∧ (decode n a).Adj ((x::xs).getLast (by simp)) x)

theorem real_sound {a : ℕ} {c : List (Fin n)} (hc : real a c) :
    ∃ l, Tour (decode n a) l (trace c) := by
  cases c with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨hlen,hnd,hchain,he⟩ := of_decide_eq_true hc
    let q : (decode n a).Walk x ((x::xs).getLast (by simp)) := ofSupport (x::xs) (by simp) hchain
    have qs : q.support = x::xs := support_ofSupport _ _
    refine ⟨_,x,_,he,q,?_,rfl,?_⟩
    · apply isCycle_iff_isPath_tail_and_le_length.mpr
      have hl := q.length_support
      rw [qs] at hl
      constructor
      · rw [isPath_def, support_tail_of_not_nil _ (by simp),support_cons,List.tail_cons,qs]; exact hnd
      rw [length_cons]; omega
    · rw [← around_eq,qs]
      rfl
end Garcia.Census
