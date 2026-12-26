module
public import SmallGraphsPowerCycles.Lemmas.Universal
@[expose] public section
namespace Garcia.Census
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles Library
variable {V : Type} (B : SimpleGraph V) (d : V → K) (P : V → V → Fin 7)
theorem card_live [Fintype V] : Fintype.card (live d) = ∑ x, size (d x) := by
  let e := Equiv.subtypeProdEquivSigmaSubtype (fun (x : V) (y : Fin 7) => y.val < size (d x))
  have count : ∀ k : K, Fintype.card {y : Fin 7 // y.val < size k} = size k := by decide +kernel
  refine (Fintype.card_congr e).trans ?_
  rw [Fintype.card_sigma]
  exact Finset.sum_congr rfl (fun x _ => count _)

private theorem inside_live (k : K) (x y : Fin 7) (h : (graph k).Adj x y) :
    x.val < size k := by
  have v : ∀ j : K, ∀ i t : Fin 7,
       (i,t) ∈ Library.edges j ∨ (t,i) ∈ Library.edges j → i.val < size j := by decide +kernel
  exact v k x y h.2

theorem retained (hp : Wire7 B P) : (padded B d P).support ⊆ live d := by
  rintro ⟨x,a⟩ h
  obtain ⟨⟨y,b⟩,he⟩ := (mem_support _).mp h
  change a.val < size (d x)
  rcases he with ⟨_,h⟩ | ⟨ha,h,_⟩
  · exact inside_live (d x) a b h
  · have z := (hp x).mapsTo (show y ∈ B.neighborSet x from ha)
    have valid : ∀ k : K, ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 →
        (socket k i).val < size k := by decide +kernel
    change a = socket (d x) (P x y) at h
    rw [h]
    exact valid _ _ (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using z)

private theorem restrictCycle {W : Type} (G : SimpleGraph W) (L : Set W)
    (h : G.support ⊆ L) {n : ℕ} : hasCycle G n → hasCycle (G.induce L) n := by
  rintro ⟨x,p,hp,rfl⟩
  have mem (v : p.toSubgraph.verts) : v.val ∈ L := by
    have hv := p.mem_verts_toSubgraph.mp v.property
    obtain ⟨e,he,hm⟩ := (p.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp hv
    apply h
    rw [mem_support]
    induction e using Sym2.ind with
    | _ a b =>
      have hab := p.adj_of_mem_edges he
      rcases Sym2.mem_iff.mp hm with eq|eq
      · exact ⟨b,eq.symm ▸ hab⟩
      · exact ⟨a,eq.symm ▸ hab.symm⟩
  let f : p.toSubgraph.coe →g G.induce L :=
    ⟨fun v => ⟨v.val,mem v⟩,fun ha => p.toSubgraph.adj_sub ha⟩
  have hi : Function.Injective f := fun a b he => Subtype.ext (congrArg (fun x : L => x.val) he)
  refine ⟨_,p.mapToSubgraph.map f, IsCycle.map hi (isCycle_mapToSubgraph.mpr hp),?_⟩
  rw [length_map]
  have eq := congrArg Walk.length p.map_mapToSubgraph_hom
  rw [length_map] at eq
  exact eq

open scoped Classical in
/-- Base four-cycles are not excluded by hypothesis. Their absence follows for nonempty cubic bases of order at most 12 admitting a §6 expansion without 4-, 8- or 16-cycles. -/
theorem lower [Fintype V] [Nonempty V] (hb : B.IsRegularOfDegree 3)
    (hc : Fintype.card V ≤ 12) (hp : Wire7 B P) (hs : safe (expand B d P)) :
    ¬hasCycle B 4 ∧ 78 ≤ Fintype.card (live d) ∧
    (Fintype.card (live d) = 78 → Nonempty (B ≃g Exoo.B)) := by
  rw [card_live]
  apply allOrders hb hc hp d
  intro m hm h
  have he := restrictCycle _ _ (retained B d P hp) h
  rcases hm with rfl|rfl|rfl
  · exact hs.1 he
  · exact hs.2.1 he
  · exact hs.2.2 he
end Garcia.Census
