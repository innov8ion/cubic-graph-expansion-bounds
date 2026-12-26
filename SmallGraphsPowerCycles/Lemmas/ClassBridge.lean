module
public import SmallGraphsPowerCycles.Lemmas.GClause
@[expose] public section
namespace Garcia.Catalog
open SimpleGraph TinyRup Gadget Terminal
variable {n : ℕ} [NeZero n]
def point (r : ℕ) (v : Fin n) : Fin n := readV n ((r >>> (4*v.val)) % 16)
def bit (a : ℕ) (i j : Fin n) := a.testBit (min i.val j.val * n + max i.val j.val)
def matchesCode (n : ℕ) [NeZero n] (a perm inv c : ℕ) :=
  (List.finRange n).all fun i =>
    (point inv (point perm i) == i) && (List.finRange n).all fun j =>
       decide (j ≤ i) || (if bit a (point perm i) (point perm j) then
        c.testBit (idx i j + 1) else c.testBit (idx i j))

theorem matched {G : SimpleGraph (Fin n)} (p : Equiv.Perm (Fin n)) {a r s c : ℕ}
    (ok : matchesCode n a r s c) (bad : ¬Sat (bits G p) c) :
    Nonempty (G ≃g decode n a) := by
  have all (i : Fin n) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ok i (List.mem_finRange i))
  have li : Function.LeftInverse (point (n := n) s) (point r) :=
    fun i => beq_iff_eq.mp (all i).1
  let f := Equiv.ofBijective _ (show Function.Bijective (point (n := n) r) from ⟨li.injective,Finite.surjective_of_injective li.injective⟩)
  have pair (i j : Fin n) (h : i < j) : (decode n a).Adj (f i) (f j) ↔ G.Adj (p i) (p j) := by
    have he := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp (all i).2 j (List.mem_finRange j))).resolve_left
      (by simpa using (not_le_of_gt h))
    change (f i ≠ f j ∧ bit a (point r i) (point r j)) ↔ _
    rw [and_iff_right (f.injective.ne h.ne)]
    split at he
    · rename_i e
      exact ⟨fun _ => Classical.byContradiction fun no => bad ⟨_,he,bits_neg no⟩,fun _ => e⟩
    · rename_i e
      exact ⟨fun y => (e y).elim,fun yes => (bad ⟨_,he,bits_pos yes⟩).elim⟩
  suffices Nonempty (decode n a ≃g G) from this.map fun e => e.symm
  refine ⟨⟨f.symm.trans p,?_⟩⟩
  intro x y
  obtain ⟨i,rfl⟩ := f.surjective x
  obtain ⟨j,rfl⟩ := f.surjective y
  simp only [Equiv.trans_apply,Equiv.symm_apply_apply]
  rcases lt_trichotomy i j with h|rfl|h
  · exact (pair i j h).symm
  · simp
  · rw [G.adj_comm,(decode n a).adj_comm]; exact (pair j i h).symm

def valid (n : ℕ) [NeZero n] (k : ℕ) (rep : ℕ → ℕ) (s c : ℕ) :=
  if s / 1048576 = 1 then countOK 0 (readV n (s%32)) c else
  if s / 1048576 = 6 then countOK 0 (readV n (s%16)) c else
  if s / 1048576 = 4 then strictClause 0 (readV n (s/32%32)) (readV n (s/1024%32)) (readV n (s%32)) c else
  decide (s%256 < k) && matchesCode n (rep (s%256)) (s >>> 8) (s >>> 56) c

def run (f : ℕ → Bool) (a len : ℕ) := (List.range len).all fun j => f (a+j)
theorem advance {f : ℕ → Bool} {a len : ℕ} (h : ∀ i < a, f i = true) (ok : run f a len) :
    ∀ i < a+len, f i = true := by
  intro i hi
  by_cases t : i < a
  · exact h _ t
  have hh := List.all_eq_true.mp ok (i-a) (List.mem_range.mpr (by omega))
  simpa [Nat.add_sub_of_le (by omega : a ≤ i)] using hh

open scoped Classical in
theorem classify {k b : ℕ} {rep src db : ℕ → ℕ} (proof : Refuted db b)
    (ok : ∀ i < b, valid n k rep (src i) (db i) = true)
    (G : SimpleGraph (Fin n)) (hg : G.IsRegularOfDegree 3) :
    ∃ i < k, Nonempty (G ≃g decode n (rep i)) := by
  have hd : Sizes 0 G := by intro x; simpa using hg x
  obtain ⟨p,hp,hl⟩ := orderExists 0 G
  by_contra bad
  apply proof (bits G p) (bits_consistent G p)
  intro i hi
  have h := ok i hi
  unfold valid at h
  split at h
  · exact count_sound hd hp _ _ h
  split at h
  · exact count_sound hd hp _ _ h
  split at h
  · exact strictSound 0 hl _ _ _ _ h
  obtain ⟨lt,he⟩ := Bool.and_eq_true_iff.mp h
  by_contra hn
  exact bad ⟨_,of_decide_eq_true lt,matched p he hn⟩
end Garcia.Catalog
