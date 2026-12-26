module
public import SmallGraphsPowerCycles.Lemmas.Wiring
@[expose] public section
namespace Garcia
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles
variable {V W : Type}
abbrev Turn (V : Type) := V × V × V
def total (f : Turn V → ℕ) (ts : List (Turn V)) := (ts.map f).sum
theorem totalCons (f : Turn V → ℕ) (t : Turn V) (ts : List (Turn V)) :
    total f (t::ts) = f t + total f ts := by simp [total]

/-- Endpoints include one external edge per visit. -/
def Spans (B : SimpleGraph V) (H : V → SimpleGraph W) (P : V → V → W) (lo hi : Turn V → ℕ) :=
  ∀ x a b, B.Adj x a → B.Adj x b → a ≠ b →
    1 ≤ lo (a,x,b) ∧ lo (a,x,b) ≤ hi (a,x,b) ∧ ∀ n,
      hasPathLength (H x) (P x a) (P x b) n ↔ lo (a,x,b) ≤ n+1 ∧ n+1 ≤ hi (a,x,b)
variable {B : SimpleGraph V} {H : V → SimpleGraph W} {P : V → V → W} {lo hi : Turn V → ℕ}
theorem limits (hP : Spans B H P lo hi) {x y : V} (q : B.Walk x y)
    (hq : q.IsPath) (a b : V) (ha : B.Adj x a) (hb : B.Adj y b)
    (hl : s(x,a) ∉ q.edges) (hr : s(y,b) ∉ q.edges)
    (hne : x = y → a ≠ b) :
    total lo (turns q a b) ≤ total hi (turns q a b) ∧ 1 ≤ total lo (turns q a b) := by
  induction q generalizing a with
  | @nil x =>
    rw [turns]
    simp [total]
    exact ⟨(hP x a b ha hb (hne rfl)).2.1,(hP x a b ha hb (hne rfl)).1⟩
  | @cons x y z hxy q ih =>
    rw [cons_isPath_iff] at hq
    rw [edges_cons] at hl hr
    have hn : a ≠ y := by rintro rfl; exact hl (by simp)
    have hl' : s(y,x) ∉ q.edges := fun e => hq.2 (q.snd_mem_support_of_mem_edges e)
    have hr' : s(z,b) ∉ q.edges := fun e => hr (List.mem_cons_of_mem _ e)
    have hz : y = z → x ≠ b := by
      rintro rfl rfl
      exact hr (by simp [Sym2.eq_swap])
    specialize ih hq.1 x hxy.symm hb hl' hr' hz
    rw [turns]
    rw [totalCons,totalCons]
    obtain ⟨hpos,hle,hvisit⟩ := hP x a y ha hxy hn
    omega

theorem pathIntervals (hP : Spans B H P lo hi) {x y : V} (q : B.Walk x y)
    (hq : q.IsPath) {a b : V} (ha : B.Adj x a) (hb : B.Adj y b)
    (hl : s(x,a) ∉ q.edges) (hr : s(y,b) ∉ q.edges)
    (hne : x = y → a ≠ b) (n : ℕ) :
    pathSum H P q (P x a) (P y b) n ↔
      total lo (turns q a b) ≤ n + 1 ∧ n + 1 ≤ total hi (turns q a b) := by
  induction q generalizing a n with
  | @nil x =>
    rw [pathSum, turns]
    simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [show (∃ r : (H x).Walk (P x a) (P x b), r.IsPath ∧ n = r.length) ↔
          hasPathLength (H x) (P x a) (P x b) n by simp [hasPathLength, eq_comm]]
    exact (hP x a b ha hb (hne rfl)).2.2 n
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
    rw [pathSum, turns]
    rw [totalCons,totalCons]
    obtain ⟨hpos,hle,hvisit⟩ := hP x a y ha hxy hn
    have tail : total lo (turns q x b) ≤ total hi (turns q x b) ∧
        1 ≤ total lo (turns q x b) := limits hP q hq.1 x b hxy.symm hb hl' hr' hz
    constructor
    · rintro ⟨r,hp,m,hm,hnm⟩
      have h1 := (hvisit _).mp ⟨r,hp,rfl⟩
      have h2 := (ih m).mp hm
      omega
    · rintro ⟨hmin,hmax⟩
      let s := max (n+1-total hi (turns q x b)) (lo (a,x,y))
      obtain ⟨r,hp,hl⟩ := (hvisit (s-1)).mpr (by unfold s; omega)
      exact ⟨r,hp,n-s,(ih _).mpr (by unfold s at *;omega),by unfold s at *;omega⟩

theorem exactRange (hP : Spans B H P lo hi) (n : ℕ) :
    window B H P n ↔
      ∃ l ts, Tour B l ts ∧ total lo ts ≤ n ∧ n ≤ total hi ts := by
  have h {x y : V} (e : B.Adj y x) (q : B.Walk x y) (hc : (q.cons e).IsCycle) :=
    pathIntervals hP q ((cons_isCycle_iff _ _).mp hc).1 e.symm e
      (by rw [Sym2.eq_swap]; exact ((cons_isCycle_iff _ _).mp hc).2)
      ((cons_isCycle_iff _ _).mp hc).2 (fun eq => (e.ne eq.symm).elim)
  constructor
  · rintro ⟨x,y,e,q,hc,m,hm,rfl⟩
    exact ⟨_,_,⟨x,y,e,q,hc,rfl,rfl⟩, (h e q hc m).mp hm⟩
  · rintro ⟨_,_,⟨x,y,e,q,hc,rfl,rfl⟩,h1,h2⟩
    have := limits hP q ((cons_isCycle_iff _ _).mp hc).1 y x e.symm e
      (by rw [Sym2.eq_swap]; exact ((cons_isCycle_iff _ _).mp hc).2)
      ((cons_isCycle_iff _ _).mp hc).2 (fun eq => (e.ne eq.symm).elim)
    refine ⟨x,y,e,q,hc,n-1,(h e q hc _).mpr ?_,?_⟩ <;> omega



end Garcia
