module
public import SmallGraphsPowerCycles.Lemmas.TerminalCore
@[expose] public section
namespace Garcia.Gadget
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles TinyRup
variable {n : ℕ} [NeZero n]
open scoped Classical
open Garcia.Terminal
def decode (n a : ℕ) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ a.testBit ((min x.val y.val)*n + max x.val y.val) = true
  symm := ⟨fun x y h => ⟨h.1.symm,by rw [min_comm,max_comm];exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

variable (t : ℕ)
def strictClause (i j k : Fin n) (c : ℕ) :=
  decide ((i.val < t ↔ j.val < t) ∧ i < j ∧ k ≠ i ∧ k ≠ j) &&
  c.testBit (idx j k + 1) && c.testBit (idx i k) &&
  (List.finRange n).all fun t => decide (t ≥ k ∨ t = i ∨ t = j) || (c.testBit (idx i t) || c.testBit (idx j t + 1))

theorem strictSound {G : SimpleGraph (Fin n)} {p : Equiv.Perm (Fin n)}
    (hp : Ordered t G p) (i j k : Fin n) (c : ℕ) (h : strictClause t i j k c = true) : Sat (bits G p) c := by
  simp only [strictClause,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hi,hij,hki,hkj⟩,neg⟩,pos⟩,earlier⟩ := h
  by_cases a : G.Adj (p j) (p k)
  · by_cases b : G.Adj (p i) (p k)
    · exact ⟨_,pos,bits_pos b⟩
    obtain ⟨t,hlt,hti,htj,he,he'⟩ := hp i j hi hij k hki hkj b a
    have ht := earlier t (List.mem_finRange _)
    rw [Bool.or_eq_true,decide_eq_true_eq] at ht
    rcases Bool.or_eq_true _ _ |>.mp (ht.resolve_left (by omega)) with a|a
    · exact ⟨_,a,bits_pos he⟩
    · exact ⟨_,a,bits_neg he'⟩
  · exact ⟨_,neg,bits_neg a⟩

end Garcia.Gadget
