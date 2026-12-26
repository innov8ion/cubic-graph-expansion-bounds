module
public import SmallGraphsPowerCycles.Lemmas.SharpShort
public section
namespace Garcia.Sharp
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles
open scoped Classical
variable {V : Type} {B : SimpleGraph V} {r : V} (e : Sockets B r)
  {P : X r → X r → Fin 15}

private theorem zero (hP : Wiring (build e) P) (hm : ∀ k, P (.inl k) (plug e k) = 14)
    {x y : X r} (q : (build e).Walk x y) (a b : X r)
    (ha : (build e).Adj x a) (hb : (build e).Adj y b)
    (ra : OnRing a) (rb : OnRing b) (hr : ∀ z ∈ q.support, OnRing z) :
    uCount P (turns q a b) = 0 := by
  have off (u v : X r) (hu : OnRing u) (hv : OnRing v) (he : (build e).Adj u v) :
      P u v ≠ 14 := by
    obtain ⟨k,rfl⟩ := hu
    obtain ⟨l,rfl⟩ := hv
    intro hh
    have eq := (hP _).injOn he ((socketAdj e k _).mpr (.inl rfl)) (hh.trans (hm k).symm)
    cases eq
  induction q generalizing a with
  | @nil x =>
    have rx := hr x (by simp)
    simp [turns,uCount,off x a rx ra ha,off x b rx rb hb]
  | @cons x z y hx q ih =>
    have rx := hr x (by simp)
    have ht : ∀ w ∈ q.support, OnRing w := fun w hw => hr w (List.mem_cons_of_mem _ hw)
    specialize ih x hx.symm hb rx ht
    have hz := ht z q.start_mem_support
    simpa [turns,uCount,off x a rx ra ha,off x z rx hz hx] using ih

variable [Fintype V]
theorem safe (hb : B.IsRegularOfDegree 3)
    (hg : ∀ v (q : B.Walk v v), q.IsCycle → 17 ≤ q.length)
    (hP : Wiring (build e) P) (hm : ∀ k, P (.inl k) (plug e k) = 14) :
    Avoids (replaceGraph (build e) (fun _ => fifteen) P) 6 := by
  refine ⟨wireCubic _ _ hP, ?_⟩
  intro m hm' hc
  have bound : 2^m ≤ 64 := Nat.pow_le_pow_right (by decide : 0 < 2) hm'
  rcases (windowLemma _ _ _ (cubic e hb) _).mp hc with ⟨_,hi⟩ | hw
  · rw [(gadgetSpectra _).2.1] at hi
    have cases : m=0 ∨ m=1 ∨ m=2 ∨ m=3 ∨ m=4 ∨ m=5 ∨ m=6 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hi
  obtain ⟨_,_,⟨x,y,hy,q,hq,rfl,rfl⟩,hl,hmin,_⟩ := (exactWindow hP _).mp hw
  have hr := confined e hb hg (q.cons hy) hq (by rw [length_cons]; omega)
  have hlen := ringLength e _ hq hr
  rw [length_cons] at hlen
  have ht : ∀ w ∈ q.support, OnRing w := fun w hw => hr w (List.mem_cons_of_mem _ hw)
  rw [zero e hP hm q y x hy.symm hy (ht y q.end_mem_support) (ht x q.start_mem_support) ht] at hmin
  omega

/-- Given a finite cubic graph with a chosen vertex and all cycles of length at least 17, construct a cubic base of girth 11 with an H₁₅ wiring avoiding powers of two through 64 in the expansion. -/
theorem generic (r : V) (hb : B.IsRegularOfDegree 3)
    (hg : ∀ v (q : B.Walk v v), q.IsCycle → 17 ≤ q.length) :
    ∃ (G : SimpleGraph (X r)) (P : X r → X r → Fin 15),
      G.IsRegularOfDegree 3 ∧ hasCycle G 11 ∧
      (∀ x (q : G.Walk x x), q.IsCycle → 11 ≤ q.length) ∧
      Wiring G P ∧ Avoids (replaceGraph G (fun _ => fifteen) P) 6 := by
  let e : Sockets B r := Fintype.equivOfCardEq (by
    rw [Fintype.card_prod,Fintype.card_prod,card_neighborSet_eq_degree,hb]
    decide)
  obtain ⟨P,hP,h⟩ := oriented e hb
  refine ⟨build e,P,cubic e hb,eleven e,?_,hP,safe e hb hg hP h⟩
  intro x q hq
  by_cases hl : q.length < 17
  · exact ringLength e q hq (confined e hb hg q hq hl)
  · omega

theorem counterexample :
    ∃ (W : Type) (_ : Fintype W) (G : SimpleGraph W) (P : W → W → Fin 15),
      G.IsRegularOfDegree 3 ∧ hasCycle G 11 ∧
      (∀ x (q : G.Walk x x), q.IsCycle → 11 ≤ q.length) ∧
      Wiring G P ∧ Avoids (replaceGraph G (fun _ => fifteen) P) 6 := by
  obtain ⟨B,hb,hg⟩ := largeBase
  exact ⟨_,_,generic (0 : Fin 2048) hb hg⟩
end Garcia.Sharp
