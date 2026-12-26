module
public import SmallGraphsPowerCycles.Lemmas.Sharp
public section
namespace Garcia
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles
open scoped Classical
variable {V : Type} {B : SimpleGraph V}

/-- In a finite cubic base, a bijective H₁₅ wiring can assign terminal u to any prescribed neighbour at each vertex. -/
theorem orient [Fintype V] (hb : B.IsRegularOfDegree 3) (m : V → V)
    (ha : ∀ x, B.Adj x (m x)) :
    ∃ P, Wiring B P ∧ ∀ x, P x (m x) = 14 := by
  obtain ⟨P,hP⟩ := existsWiring B hb
  let T := ({14,7,0} : Set (Fin 15))
  let E (x : V) := Equiv.swap (P x (m x)) 14
  have perm (x : V) : Set.MapsTo (E x) T T := by
    intro a h
    have hm : P x (m x) ∈ T := (hP x).mapsTo (ha x)
    by_cases e : a = P x (m x)
    · subst a; simp [E,T]
    by_cases f : a = 14
    · subst a; simpa [E] using hm
    rw [show E x a = a from Equiv.swap_apply_of_ne_of_ne e f]
    exact h
  refine ⟨fun x y => E x (P x y),?_,fun x => Equiv.swap_apply_left _ _⟩
  intro x
  refine ⟨fun y hy => perm x ((hP x).mapsTo hy),
    fun _ hu _ hv h => (hP x).injOn hu hv ((E x).injective h),?_⟩
  intro a ha'
  obtain ⟨v,hv,he⟩ := (hP x).surjOn (perm x ha')
  exact ⟨v,hv,by simp [he,E]⟩

namespace Sharp
variable {r : V} (e : Sockets B r)
@[expose] def plug (k : K) : X r :=
  .inr ((e k).1,⟨(e k).2.val, (show B.Adj r _ from (e k).2.property).ne'⟩)

theorem socketAdj (k : K) (z : X r) : (build e).Adj (.inl k) z ↔
    z = plug e k ∨ ∃ l, rim.Adj k l ∧ z = .inl l := by
  rcases z with l|⟨i,v⟩
  · simp [build,rel,plug]
  · simp [build,rel,plug, Subtype.ext_iff,eq_comm]

theorem outsideAdj (i : I) (v : {v : V // v ≠ r}) (z : X r)
    (h : (build e).Adj (.inr (i,v)) z) : project r i z ≠ v.val := by
  rcases z with l|⟨j,w⟩
  · exact v.property.symm
  · obtain ⟨he,ha⟩ : i = j ∧ B.Adj v.val w.val := h
    simpa [project,he] using ha.ne'

variable [Fintype V]
theorem cubic (hb : B.IsRegularOfDegree 3) : (build e).IsRegularOfDegree 3 := by
  rintro (k|⟨i,v⟩) <;> rw [← card_neighborFinset_eq_degree]
  · let emb : K ↪ X r := ⟨Sum.inl,Sum.inl_injective⟩
    have eq : (build e).neighborFinset (.inl k) =
        insert (plug e k) ((rim.neighborFinset k).map emb) := by
      ext z
      rw [mem_neighborFinset, socketAdj, Finset.mem_insert, Finset.mem_map]
      simp only [mem_neighborFinset,emb,Function.Embedding.coeFn_mk,eq_comm]
    have hn : plug e k ∉ (rim.neighborFinset k).map emb := by simp [plug,emb]
    rw [eq,Finset.card_insert_of_notMem hn,Finset.card_map,card_neighborFinset_eq_degree]
    exact congrArg (·+1) (rimDegree (v := k))
  · have good (z : X r) (hz : z ∈ (build e).neighborFinset (.inr (i,v))) :
        B.Adj v.val (project r i z) ∧ point e i (project r i z) v.val = z := by
      have h := (mem_neighborFinset ..).mp hz
      have h' := (outsideAdj e i v z h).symm
      obtain ⟨ha,_,he⟩ := projected e i _ _ h (by simpa [project] using h')
      simpa [project] using And.intro ha he
    refine Eq.trans ?_ (hb v.val)
    rw [← card_neighborFinset_eq_degree]
    refine Finset.card_bij (fun z _ => project r i z)
      (fun z hz => (mem_neighborFinset ..).mpr (good z hz).1) ?_ ?_
    · intro a ha b hb' eq
      exact (good a ha).2.symm.trans ((congrArg (fun z => point e i z v.val) eq).trans (good b hb').2)
    · intro w hw
      rw [mem_neighborFinset] at hw
      by_cases h : w = r
      · subst w
        let k := e.symm (i,⟨v.val,hw.symm⟩)
        refine ⟨.inl k, (mem_neighborFinset ..).mpr ?_,rfl⟩
        simp [build,rel,k]
      · refine ⟨.inr (i,⟨w,h⟩), (mem_neighborFinset ..).mpr ?_, by simp [project]⟩
        exact ⟨rfl,hw⟩

theorem oriented (hb : B.IsRegularOfDegree 3) :
    ∃ P, Wiring (build e) P ∧ ∀ k, P (.inl k) (plug e k) = 14 := by
  have ex (x : X r) : ∃ y, (build e).Adj x y := by
    obtain ⟨y,hy⟩ := (build e).degree_pos_iff_nonempty.mp
      (show 0 < (build e).degree x by rw [cubic e hb x]; decide)
    exact ⟨y,hy⟩
  choose m hm using ex
  obtain ⟨P,hP,h⟩ := orient (cubic e hb) (fun x => Sum.elim (plug e) (fun v => m (.inr v)) x)
    (by rintro (k|v); exact (socketAdj e k _).mpr (.inl rfl); exact hm _)
  exact ⟨P,hP,fun k => h (.inl k)⟩
end Sharp
end Garcia
