module
public import SmallGraphsPowerCycles.Lemmas.Mixed
@[expose] public section
namespace Garcia.Exoo
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles

theorem cost {x y} (p : B.Walk x y) (hp : p.IsPath) (u : U) (a b : V) :
    3 * (p.length+1) ≤ total (lo u) (turns p a b) + (if 0 ∈ p.support then 2 else 0) := by
  induction p generalizing a with
  | @nil x =>
    simp [turns,total,lo,eq_comm (a := (0:V))]; split_ifs <;> omega
  | @cons x z y he q ih =>
    obtain ⟨hq,hx⟩ := (cons_isPath_iff ..).mp hp
    specialize ih hq x
    rw [length_cons,turns,totalCons,support_cons]
    by_cases h : x = 0
    · subst x; simp [lo,hx] at ih ⊢;omega
    · simp [lo,h,Ne.symm h]; split_ifs at * <;> omega

def clear (a b : ℕ) := decide ((4 < a ∨ b < 4) ∧ (8 < a ∨ b < 8) ∧ (16 < a ∨ b < 16))
def test (u : U) (y b : V) : ℕ → V → V → List V → ℕ → ℕ → Bool
  | 0, a,x,_,d,e => if x ≠ y then true else clear (d + lo u (a,x,b)) (e + hi (a,x,b))
  | k+1,a,x,seen,d,e =>
    if x = y then clear (d + lo u (a,x,b)) (e + hi (a,x,b)) else
    (nbr x).all fun z => decide (z = a ∨ z ∈ seen) ||
      test u y b k x z (x::seen) (d + lo u (a,x,z)) (e + hi (a,x,z))
def pass (u : U) := (List.finRange 12).all fun x =>
  (nbr x).all fun y => test u y x 5 y x [] 0 0

theorem test_sound {u : U} {x y : V} (p : B.Walk x y) (hp : p.IsPath)
    (a b : V) (ha : s(x,a) ∉ p.edges) (seen : List V)
    (hs : ∀ v ∈ p.support, v ∉ seen) (d e k : ℕ) (hk : p.length ≤ k)
    (ok : test u y b k a x seen d e = true) :
    clear (d+total (lo u) (turns p a b)) (e+total hi (turns p a b)) = true := by
  induction p generalizing a seen d e k with
  | @nil x =>
    cases k <;> simpa [turns,total,test] using ok
  | @cons x z y h q ih =>
    obtain ⟨hq,hx⟩ := (cons_isPath_iff ..).mp hp
    have ne : x ≠ y := by rintro rfl; exact hx q.end_mem_support
    have nz : z ≠ a := by rintro rfl; exact ha (by simp)
    have sn : z ∉ seen := hs z (by simp)
    have hs' : ∀ v ∈ q.support, v ∉ x :: seen := by
      intro v hv he
      rcases List.mem_cons.mp he with rfl|he
      · contradiction
      · exact hs _ (List.mem_cons_of_mem _ hv) he
    rw [length_cons] at hk
    cases k with
    | zero => omega
    | succ k =>
      rw [test,ite_eq_right ne,List.all_eq_true] at ok
      have hc := (Bool.or_eq_true _ _).mp (ok z h)
      have step := ih hq x (fun h => hx (q.snd_mem_support_of_mem_edges h)) _ hs'
        _ _ k (by omega) (hc.resolve_left (by simp [nz,sn]))
      rw [turns,totalCons,totalCons,← Nat.add_assoc,← Nat.add_assoc]
      exact step

theorem works {u : U} (hu : Valid u) (ok : pass u = true) : Works u := by
  refine ⟨hu,?_⟩
  intro n hn hc
  obtain ⟨_,_,⟨x,y,h,q,hq,rfl,rfl⟩,a,b⟩ := (spectrum hu n hn).mp hc
  obtain ⟨hp,he⟩ := (cons_isCycle_iff ..).mp hq
  have len := cost q hp u y x
  have good := List.all_eq_true.mp (List.all_eq_true.mp ok x (List.mem_finRange _)) y h.symm
  unfold Forbidden at hn
  have := test_sound q hp y x (by rw [Sym2.eq_swap];exact he) [] (by simp) 0 0 5
    (by split at len <;> omega) good
  simp only [clear,decide_eq_true_eq,Nat.zero_add] at this
  omega
end Garcia.Exoo
