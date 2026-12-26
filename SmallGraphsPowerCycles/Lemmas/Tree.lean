module
public import SmallGraphsPowerCycles.Lemmas.Turns
@[expose] public section
namespace Garcia.Census
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles Gadget
variable {n : ℕ}
abbrev F (n : ℕ) := Fin n
inductive Tree (n : ℕ) where
  | big
  | hit (i : ℕ)
  | split (v : Fin n) (a b c : Tree n)
  | face (v x y z : Fin n) (a b c : Tree n)

def floor (m : ℕ) := if m = 0 then 1 else if 7 ≤ m then 7 else m
def roof (s : Fin n → ℕ) (t : Turn (Fin n)) :=
  let m := s t.2.1
  if m = 1 then 1 else if m = 3 then 2 else
  if m = t.1.val+8 ∨ m = t.2.2.val+8 then 3 else 4
def put (s : Fin n → ℕ) (v : Fin n) (m : ℕ) := fun x => if x = v then m else s x
def check (a N k : ℕ) (cs : ℕ → List (Fin n)) : Tree n → (Fin n → ℕ) → Bool
 | .big,s => decide (N < ((List.finRange n).map fun i => floor (s i)).sum)
 | .hit i,s =>
    let ts := trace (cs i)
    decide (i < k) && decide (total (roof s) ts < Cut.demand (total (fun t => floor (s t.2.1)) ts))
 | .split v x y z,s =>
    check a N k cs x (put s v 1) && check a N k cs y (put s v 3) && check a N k cs z (put s v 7)
 | .face v i j l x y z,s =>
    decide (s v = 7) && ((List.finRange n).all fun w => decide ((decode n a).Adj v w → w = i ∨ w = j ∨ w = l)) &&
    check a N k cs x (put s v (i.val+8)) && check a N k cs y (put s v (j.val+8)) &&
    check a N k cs z (put s v (l.val+8))

def Fit (b : Fin n → ℕ) (u : Fin n → Fin n) (s : Fin n → ℕ) :=
  ∀ x, s x = 0 ∨ s x = b x ∨ (b x = 7 ∧ s x = (u x).val + 8)

def Ready (B : SimpleGraph (Fin n)) (b : Fin n → ℕ) (u : Fin n → Fin n) :=
  (∀ x, b x = 1 ∨ b x = 3 ∨ b x = 7) ∧ (∀ x, B.Adj x (u x)) ∧
  ∀ l ts, Tour B l ts → Cut.demand (total (fun t => b t.2.1) ts) ≤
    total (fun t => Cut.room b (u t.2.1) t) ts

theorem sound {a N k : ℕ} {cs : ℕ → List (Fin n)} {b : Fin n → ℕ} {u : Fin n → Fin n}
    (h : Ready (decode n a) b u) (cycles : ∀ i < k, real a (cs i) = true)
    (t : Tree n) (s : Fin n → ℕ) (hs : Fit b u s) (ok : check a N k cs t s = true) :
    N < ∑ x, b x := by
  induction t generalizing s with
  | big =>
    have eq : ((List.finRange n).map b).sum = ∑ i, b i := by
      rw [← List.sum_toFinset b (List.nodup_finRange n)]
      simp
    rw [← eq]
    refine lt_of_lt_of_le (of_decide_eq_true ok) ?_
    generalize List.finRange n = L
    induction L with
    | nil => exact le_rfl
    | cons v l ih =>
      simp only [List.map_cons,List.sum_cons]
      apply Nat.add_le_add _ ih
      have := hs v
      have := h.1 v
      unfold floor
      split_ifs <;> omega
  | hit i =>
    obtain ⟨hi,hbad⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨l,hc⟩ := real_sound (cycles i (of_decide_eq_true hi))
    have top := Cut.ordered (fun t : Turn (Fin n) => floor (s t.2.1))
        (fun t => b t.2.1) (trace (cs i)) (by
      intro t _
      have := hs t.2.1
      have := h.1 t.2.1
      unfold floor; split_ifs <;> omega)
    have mono : ∀ p q, p ≤ q → Cut.demand p ≤ Cut.demand q := by
      intro p q hp; unfold Cut.demand; split_ifs <;> omega
    have low := Cut.ordered (fun t => Cut.room b (u t.2.1) t) (roof s) (trace (cs i)) (by
      rintro ⟨i,v,j⟩ _
      have := hs v
      have := h.1 v
      simp only [Cut.room,roof]
      split_ifs <;> omega)
    exact False.elim ((not_lt_of_ge (((mono _ _ top).trans (h.2.2 l _ hc)).trans low))
      (of_decide_eq_true hbad))
  | split v x y z ix iy iz =>
    simp only [check,Bool.and_eq_true] at ok
    have e (m : ℕ) (hm : b v = m) : Fit b u (put s v m) := by
      intro w
      by_cases hw : w = v
      · subst w; exact .inr (.inl (by simp [put,hm]))
      · simpa [put,hw] using hs w
    rcases h.1 v with g|g|g
    · exact ix _ (e _ g) ok.1.1
    · exact iy _ (e _ g) ok.1.2
    · exact iz _ (e _ g) ok.2
  | face v i j l x y z ix iy iz =>
    simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
    have hv : b v = 7 := by have := hs v; have := ok.1.1.1.1; omega
    have e (w : Fin n) (hw : u v = w) : Fit b u (put s v (w.val+8)) := by
      intro m
      by_cases hm : m = v
      · subst m; exact .inr (.inr ⟨hv,by simp [put,hw]⟩)
      · simpa [put,hm] using hs m
    rcases ok.1.1.1.2 (u v) (List.mem_finRange _) (h.2.1 v) with g|g|g
    · exact ix _ (e _ g) ok.1.1.2
    · exact iy _ (e _ g) ok.1.2
    · exact iz _ (e _ g) ok.2
end Garcia.Census
