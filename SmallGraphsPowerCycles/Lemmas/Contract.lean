module
public import SmallGraphsPowerCycles.Lemmas.Bounds
public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public section
namespace Garcia.Contract
open SimpleGraph SimpleGraph.Walk
open scoped Classical
variable {X V : Type} {G : SimpleGraph X} {B : SimpleGraph V}
-- Cubic circuit argument from visits and circuit_cubic in this project’s Lemmas/Window.lean.
section
variable (B : SimpleGraph V)
private theorem visits [DecidableEq V] {u v : V} (p : B.Walk u v) (x : V) :
    (p.edges.filter fun e => decide (x ∈ e)).length + (if x = v then 1 else 0) =
      2 * p.support.tail.count x + (if x = u then 1 else 0) := by
  induction p with
  | nil => simp
  | @cons a b c h q ih =>
    rw [edges_cons, List.filter_cons, support_cons, List.tail_cons, ← q.cons_tail_support,
        List.count_cons]
    have hab := h.ne
    by_cases ha : x = a
    · subst a
      simp [Sym2.mem_iff, hab, Ne.symm hab] at ih ⊢
      omega
    by_cases hb : x = b
    · subst b
      simp [Sym2.mem_iff, ha] at ih ⊢
      omega
    simp [Sym2.mem_iff, ha, hb, Ne.symm hb] at ih ⊢
    omega

private theorem circuit_cubic [B.LocallyFinite] (hB : B.IsRegularOfDegree 3)
    {a : V} {p : B.Walk a a} (hp : p.IsCircuit) : p.IsCycle := by
  classical
  refine ⟨hp, List.nodup_iff_count_le_one.mpr ?_⟩
  intro x
  let l := p.edges.filter fun e => decide (x ∈ e)
  have hsub : l.toFinset ⊆ B.incidenceFinset x := by
    intro e he
    obtain ⟨hm,hx⟩ := List.mem_filter.mp (List.mem_toFinset.mp he)
    exact mem_incidenceFinset.mpr ⟨p.edges_subset_edgeSet hm, of_decide_eq_true hx⟩
  have hb := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup (hp.edges_nodup.filter _), card_incidenceFinset_eq_degree,
    hB x] at hb
  have hv := visits B p x
  omega

end

/-- Assume as in h that f maps each noncollapsed edge to a base edge and lift recovers the original edge.
The lifted edges of the projected walk form a sublist of the original edge list. -/
private theorem compress (f : X → V) (lift : Sym2 V → Sym2 X)
    (h : ∀ x y, G.Adj x y → f x ≠ f y →
      B.Adj (f x) (f y) ∧ lift s(f x,f y) = s(x,y))
    {x y : X} (p : G.Walk x y) :
    ∃ q : B.Walk (f x) (f y), (q.edges.map lift).Sublist p.edges ∧
      (q.length = 0 → ∀ z ∈ p.support, f z = f x) := by
  induction p with
  | nil => exact ⟨.nil,.slnil,by simp⟩
  | @cons x y z e p ih =>
    obtain ⟨q,hs,hz⟩ := ih
    by_cases he : f x = f y
    · refine ⟨q.copy he.symm rfl, by simpa only [edges_copy,edges_cons] using hs.cons s(x,y),?_⟩
      simp only [length_copy, support_cons, List.mem_cons]
      rintro hq u (rfl|hu)
      · rfl
      · exact (hz hq _ hu).trans he.symm
    · obtain ⟨e',el⟩ := h x y e he
      exact ⟨q.cons e', by rw [edges_cons,edges_cons,List.map_cons,el]; exact hs.cons_cons _,
        by simp⟩

theorem collapse [B.LocallyFinite] (hb : B.IsRegularOfDegree 3)
    (hg : ∀ v (q : B.Walk v v), q.IsCycle → 17 ≤ q.length)
    (f : X → V) (lift : Sym2 V → Sym2 X)
    (h : ∀ x y, G.Adj x y → f x ≠ f y →
      B.Adj (f x) (f y) ∧ lift s(f x,f y) = s(x,y))
    {x : X} (p : G.Walk x x) (hp : p.IsCycle) (hl : p.length < 17) :
    ∀ z ∈ p.support, f z = f x := by
  obtain ⟨q,hs,hz⟩ := compress f lift h p
  apply hz
  by_contra hn
  have ht : q.IsTrail := (isTrail_def _).mpr
    (List.Nodup.of_map lift (hp.edges_nodup.sublist hs))
  have hq := hg _ q (circuit_cubic B hb ⟨ht,fun eq => hn (by rw [eq]; rfl)⟩)
  have hh := hs.length_le
  simp only [List.length_map,length_edges] at hh
  omega
end Garcia.Contract
