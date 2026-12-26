module
public import SmallGraphsPowerCycles.Lemmas.Good
public section
namespace Garcia.Exoo
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles
open scoped Classical
@[expose] def active : Set (V × Fin 7) := {v | v.1 ≠ 0 ∨ v.2 = 0}
instance memActive : DecidablePred (fun v => v ∈ active) := fun v =>
  inferInstanceAs (Decidable (v.1 ≠ 0 ∨ v.2 = 0))
@[expose] def actual (u : U) := (G u).induce active
theorem cardActive : Fintype.card active = 78 := by decide +kernel
theorem sub (u : U) : (G u).support ⊆ active := by
  rintro ⟨x,a⟩ h
  obtain ⟨⟨y,b⟩,he⟩ := (mem_support _).mp h
  show x ≠ 0 ∨ a = 0
  by_cases hx : x = 0
  · subst x
    right
    change ((_ = _ ∧ (H 0).Adj a b) ∨ (B.Adj 0 y ∧ a = prt u 0 y ∧ b = prt u y 0)) at he
    simp [H,prt] at he
    exact he.2.1
  · exact .inl hx

theorem faithful (u : U) (n : ℕ) : hasCycle (actual u) n ↔ hasCycle (G u) n := by
  constructor
  · rintro ⟨x,p,hp,rfl⟩
    let f : actual u →g G u := ⟨Subtype.val,fun h => h⟩
    exact ⟨_,p.map f,hp.map (show Function.Injective f from Subtype.val_injective),length_map ..⟩
  rintro ⟨x,p,hp,rfl⟩
  have mem (v : p.toSubgraph.verts) : v.val ∈ active := by
    have hv := p.mem_verts_toSubgraph.mp v.property
    obtain ⟨e,he,h⟩ := (p.mem_support_iff_exists_mem_edges_of_not_nil hp.not_nil).mp hv
    apply sub u
    rw [mem_support]
    induction e using Sym2.ind with
    | _ a b =>
      have hab := p.adj_of_mem_edges he
      rcases Sym2.mem_iff.mp h with h|h
      · exact ⟨b,h.symm ▸ hab⟩
      · exact ⟨a,h.symm ▸ hab.symm⟩
  let f : p.toSubgraph.coe →g actual u :=
    ⟨fun v => ⟨v.val,mem v⟩,fun h => p.toSubgraph.adj_sub h⟩
  have hi : Function.Injective f := fun a b h => Subtype.ext (congrArg (fun x : active => x.val) h)
  refine ⟨_,p.mapToSubgraph.map f, IsCycle.map hi (isCycle_mapToSubgraph.mpr hp),?_⟩
  rw [length_map]
  have eq := congrArg Walk.length p.map_mapToSubgraph_hom
  rw [length_map] at eq
  exact eq

/-- Verify the particular orientation used for both attainment proofs. -/
theorem positive : Works selected := by
  apply works
  · exact (show selected 0 = 0 ∧ ∀ x, x ≠ 0 → selected x ∈ nbr x by decide +kernel)
  · decide +kernel
end Garcia.Exoo
