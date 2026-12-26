module
public import SmallGraphsPowerCycles.Lemmas.SharpCubic
public section
namespace Garcia.Sharp
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles
open scoped Classical
variable {V : Type} {B : SimpleGraph V} {r : V} (e : Sockets B r)

@[expose] def OnRing (x : X r) := ∃ k : K, x = .inl k

theorem confined [B.LocallyFinite] (hb : B.IsRegularOfDegree 3)
    (hg : ∀ v (q : B.Walk v v), q.IsCycle → 17 ≤ q.length)
    {x : X r} (p : (build e).Walk x x) (hp : p.IsCycle) (hl : p.length < 17) :
    ∀ z ∈ p.support, OnRing z := by
  rintro (k|⟨i,v⟩) hz
  · exact ⟨k,rfl⟩
  have con := shortConstant e hb hg p hp hl i
  have eq (u : X r) (h : u ∈ p.support) : u = .inr (i,v) := by
    have he : project r i u = v.val := by
      simpa only [project,ite_true] using (con u h).trans (con _ hz).symm
    rcases u with l|⟨j,w⟩
    · exact (v.property he.symm).elim
    · by_cases hij : i = j
      · subst j
        simp [project] at he
        rw [Subtype.ext he]
      · exact (v.property (by simpa [project,hij] using he.symm)).elim
  exact ((p.adj_snd hp.not_nil).ne ((eq x p.start_mem_support).trans
    (eq p.snd (p.getVert_mem_support 1)).symm)).elim

private lemma propagate (P : Fin 11 → Prop) (step : ∀ a b, P a → (cycleGraph 11).Adj a b → P b)
    {a b} (q : (cycleGraph 11).Walk a b) (ha : P a) : P b := by
  induction q with
  | nil => exact ha
  | cons h _ ih => exact ih (step _ _ ha h)

theorem ringLength [Fintype V] {x : X r} (p : (build e).Walk x x) (hp : p.IsCycle)
    (hr : ∀ z ∈ p.support, OnRing z) : 11 ≤ p.length := by
  let f : K → X r := Sum.inl
  have step (a b : K) (ha : f a ∈ p.support) (h : rim.Adj a b) :
      f b ∈ p.support := by
    have s : p.toSubgraph.neighborSet (f a) ⊆ f '' rim.neighborSet a := by
      intro z hz
      have ha' : p.toSubgraph.Adj (f a) z := hz
      obtain ⟨l,rfl⟩ := hr z (p.snd_mem_support_of_mem_edges
        (adj_toSubgraph_iff_mem_edges.mp ha'))
      exact ⟨l,p.toSubgraph.adj_sub ha',rfl⟩
    have eq := Set.eq_of_subset_of_ncard_le s (by
      rw [hp.ncard_neighborSet_toSubgraph_eq_two ha,
        Set.ncard_image_of_injective _ (show Function.Injective f from Sum.inl_injective),
        ncard_neighborSet,rimDegree])
    have hb : f b ∈ p.toSubgraph.neighborSet (f a) := eq.symm ▸
      (show f b ∈ f '' rim.neighborSet a from ⟨b,h,rfl⟩)
    exact p.snd_mem_support_of_mem_edges (adj_toSubgraph_iff_mem_edges.mp hb)
  obtain ⟨⟨j,a⟩,ha⟩ := hr x p.start_mem_support
  let g : Fin 11 → X r := fun b => .inl (j,b)
  have all (b : Fin 11) : g b ∈ p.support.tail := by
    have hm : g a ∈ p.support := ha ▸ p.start_mem_support
    obtain ⟨q⟩ := (connected_cycleGraph_add_one (n := 10)).preconnected a b
    have hh := propagate (fun k => g k ∈ p.support)
      (fun a b ha he => step (j,a) (j,b) ha ⟨rfl,he⟩) q hm
    rcases p.mem_support_iff.mp hh with h|h
    · exact h.symm ▸ end_mem_tail_support hp.not_nil
    · exact h
  have hi : (Finset.univ : Finset (Fin 11)).card ≤ p.support.tail.toFinset.card :=
    Finset.card_le_card_of_injOn g (fun b _ => List.mem_toFinset.mpr (all b))
      (show Function.Injective g from fun _ _ e => (Prod.mk.inj (Sum.inl.inj e)).2).injOn
  simpa [List.toFinset_card_of_nodup hp.support_nodup] using hi

theorem eleven : hasCycle (build e) 11 := by
  let f : cycleGraph 11 →g build e := ⟨fun b => .inl (0,b),fun h => ⟨rfl,h⟩⟩
  exact ⟨_, (cycleGraph.cycle 8).map f, (isCycle_map_iff_of_injective
    (show Function.Injective f from fun _ _ h => (Prod.mk.inj (Sum.inl.inj h)).2)).mpr
    cycleGraph.isCycle_cycle, by rw [length_map,cycleGraph.length_cycle]⟩
end Garcia.Sharp
