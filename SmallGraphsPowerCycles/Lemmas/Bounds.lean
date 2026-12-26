module

public import SmallGraphsPowerCycles.Lemmas.Wiring
public import SmallGraphsPowerCycles.Lemmas.LargeBase

public section
namespace SmallGraphsPowerCycles
open SimpleGraph SimpleGraph.Walk
open scoped Classical

variable {V : Type} {B : SimpleGraph V} {P : V → V → Fin 15}

private theorem reversePath {a b : Fin 15} {n : ℕ} :
    hasPathLength fifteen a b n ↔ hasPathLength fifteen b a n := by
  constructor <;> rintro ⟨p,hp,rfl⟩ <;> exact ⟨p.reverse,hp.reverse,length_reverse p⟩

/-- For two distinct incident edges under a bijective H₁₅ wiring, the internal path lengths are 3 to 14 if one endpoint is u, and 5 to 14 otherwise. -/
private theorem visitInterval {x a b : V} (hP : Wiring B P)
    (ha : B.Adj x a) (hb : B.Adj x b) (h : a ≠ b) (n : ℕ) :
    hasPathLength fifteen (P x a) (P x b) n ↔
      5 ≤ n + 2 * (if P x a = 14 ∨ P x b = 14 then 1 else 0) ∧ n ≤ 14 := by
  have hne : P x a ≠ P x b := fun e => h ((hP x).injOn ha hb e)
  have h₁ := (hP x).mapsTo (show a ∈ B.neighborSet x from ha)
  have h₂ := (hP x).mapsTo (show b ∈ B.neighborSet x from hb)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h₁ h₂
  obtain ⟨_,_,_,_,_,huv,huw,hvw⟩ := gadgetSpectra n
  have hvu := reversePath.trans huv
  have hwu := reversePath.trans huw
  have hwv := reversePath.trans hvw
  rcases h₁ with e|e|e <;> rcases h₂ with f|f|f <;>
    simp [e, f, huv, huw, hvw, hvu, hwu, hwv] at hne ⊢

private theorem uCountLe {x y : V} (q : B.Walk x y) (a b : V) :
    uCount P (turns q a b) ≤ q.length + 1 := by
  induction q generalizing a with
  | nil => simp [turns, uCount]; split <;> simp
  | @cons x y z he q ih =>
    specialize ih x
    simp only [turns, length_cons, uCount, List.map_cons, List.sum_cons] at *
    split <;> omega

theorem pathInterval (hP : Wiring B P) {x y : V} (q : B.Walk x y)
    (hq : q.IsPath) {a b : V} (ha : B.Adj x a) (hb : B.Adj y b)
    (hl : s(x,a) ∉ q.edges) (hr : s(y,b) ∉ q.edges)
    (hne : x = y → a ≠ b) (n : ℕ) :
    pathSum (fun _ => fifteen) P q (P x a) (P y b) n ↔
      4 * (q.length + 1) ≤ n + 1 ∧ 6 * (q.length + 1) ≤ n + 1 + 2 * uCount P (turns q a b) ∧
      n + 1 ≤ 15 * (q.length + 1) := by
  induction q generalizing a n with
  | @nil x =>
    rw [pathSum, turns]
    simp only [uCount, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, length_nil,
      Nat.add_zero]
    rw [show (∃ r : fifteen.Walk (P x a) (P x b), r.IsPath ∧ n = r.length) ↔
          hasPathLength fifteen (P x a) (P x b) n by simp [hasPathLength, eq_comm]]
    rw [visitInterval hP ha hb (hne rfl)]
    split <;> omega
  | @cons x y z hxy q ih =>
    rw [cons_isPath_iff] at hq
    rw [edges_cons] at hl hr
    have hn : a ≠ y := by rintro rfl; exact hl (by simp)
    have hl' : s(y,x) ∉ q.edges := fun e => hq.2 (q.snd_mem_support_of_mem_edges e)
    have hr' : s(z,b) ∉ q.edges := fun e => hr (List.mem_cons_of_mem _ e)
    have hz : y = z → x ≠ b := by
      rintro rfl rfl
      exact hr (by simp [Sym2.eq_swap])
    specialize ih hq.1 hxy.symm hb hl' hr' hz
    rw [pathSum, turns, length_cons]
    have hc : ∀ t ts, uCount P (t :: ts) =
        (if P t.2.1 t.1 = 14 ∨ P t.2.1 t.2.2 = 14 then 1 else 0) + uCount P ts := by
      intros; simp [uCount]
    rw [hc]
    dsimp only
    constructor
    · rintro ⟨r,hp,m,hm,hnm⟩
      have h1 := (visitInterval hP ha hxy hn _).mp ⟨r,hp,rfl⟩
      have h2 := (ih m).mp hm
      split_ifs at * <;> omega
    · rintro ⟨hlow,hmin,hmax⟩
      have bound := uCountLe (P := P) q x b
      let d := n - 15 * (q.length + 1)
      let s := max d (if P x a = 14 ∨ P x y = 14 then 3 else 5)
      have hs : hasPathLength fifteen (P x a) (P x y) s := by
        rw [visitInterval hP ha hxy hn]
        unfold s d
        split_ifs <;> omega
      obtain ⟨r,hp,hlen⟩ := hs
      refine ⟨r,hp,n-s-1,(ih _).mpr ?_,?_⟩ <;>
        unfold s d at * <;> split_ifs at * <;> omega

theorem exactWindow (hP : Wiring B P) (n : ℕ) :
    window B (fun _ => fifteen) P n ↔
      ∃ l ts, Tour B l ts ∧ 4*l ≤ n ∧ 6*l ≤ n + 2*uCount P ts ∧ n ≤ 15*l := by
  have h {x y : V} (e : B.Adj y x) (q : B.Walk x y) (hc : (q.cons e).IsCycle) :=
    pathInterval hP q ((cons_isCycle_iff _ _).mp hc).1 e.symm e
      (by rw [Sym2.eq_swap]; exact ((cons_isCycle_iff _ _).mp hc).2)
      ((cons_isCycle_iff _ _).mp hc).2 (fun eq => (e.ne eq.symm).elim)
  constructor
  · rintro ⟨x,y,e,q,hc,m,hm,rfl⟩
    exact ⟨_,_,⟨x,y,e,q,hc,rfl,rfl⟩, (h e q hc m).mp hm⟩
  · rintro ⟨_,_,⟨x,y,e,q,hc,rfl,rfl⟩,h1,h2,h3⟩
    refine ⟨x,y,e,q,hc,n-1,(h e q hc _).mpr ?_,?_⟩ <;> omega

end SmallGraphsPowerCycles
