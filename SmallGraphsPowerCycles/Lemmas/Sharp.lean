module
public import SmallGraphsPowerCycles.Lemmas.Contract
public section
namespace Garcia.Sharp
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles
open scoped Classical
abbrev I := Fin 11
abbrev K := Fin 3 × Fin 11
@[expose] def rim : SimpleGraph K where
  Adj x y := x.1 = y.1 ∧ (cycleGraph 11).Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2.ne rfl⟩

theorem rimDegree (v : K) : rim.degree v = 2 := by
  let emb : Fin 11 ↪ K := ⟨Prod.mk v.1,fun _ _ h => (Prod.mk.inj h).2⟩
  have eq : rim.neighborFinset v = ((cycleGraph 11).neighborFinset v.2).map emb := by
    ext ⟨j,w⟩
    rw [mem_neighborFinset,Finset.mem_map]
    constructor
    · exact fun h => ⟨w,(mem_neighborFinset ..).mpr h.2,Prod.ext h.1 rfl⟩
    · rintro ⟨a,ha,he⟩
      obtain ⟨hj,hw⟩ := Prod.mk.inj (show (v.1,a) = (j,w) from he)
      exact ⟨hj,hw ▸ (mem_neighborFinset ..).mp ha⟩
  rw [← card_neighborFinset_eq_degree,eq,Finset.card_map,card_neighborFinset_eq_degree]
  exact cycleGraph_degree_three_le (n := 8)
variable {V : Type} {B : SimpleGraph V} {r : V}
abbrev X (r : V) := K ⊕ (I × {v : V // v ≠ r})
abbrev Sockets (B : SimpleGraph V) (r : V) := K ≃ I × B.neighborSet r
variable (e : Sockets B r)

@[expose] def rel : X r → X r → Prop
  | .inl k, .inl l => rim.Adj k l
  | .inl k, .inr (i,v) => (e k).1 = i ∧ (e k).2.val = v.val
  | .inr (i,v), .inl k => (e k).1 = i ∧ (e k).2.val = v.val
  | .inr (i,u), .inr (j,v) => i = j ∧ B.Adj u.val v.val

/-- Delete r from each of eleven copies of B. The bijection e links the vertices of
three disjoint 11-cycles to the former neighbours of r in those copies. -/
@[expose] def build : SimpleGraph (X r) where
  Adj := rel e
  symm := by
    constructor
    rintro (k|⟨i,u⟩) (l|⟨j,v⟩) h
    · exact SimpleGraph.Adj.symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.symm⟩
  loopless := by
    constructor
    rintro (k|⟨i,u⟩) h
    · exact rim.loopless.irrefl k h
    · exact B.loopless.irrefl _ h.2

@[expose] def project (r : V) (i : I) : X r → V
  | .inl _ => r
  | .inr (j,v) => if i = j then v.val else r

@[expose] noncomputable def point (i : I) (v w : V) : X r :=
  if h : v ≠ r then .inr (i,⟨v,h⟩)
  else if hw : B.Adj r w then .inl (e.symm (i,⟨w,hw⟩)) else .inl 0

theorem atSocket {i : I} {u : {v : V // v ≠ r}} {k : K}
    (h : (e k).1 = i ∧ (e k).2.val = u.val) :
    B.Adj r u.val ∧ point e i r u.val = .inl k := by
  have ha : B.Adj r u.val := h.2 ▸ (e k).2.property
  have eq : (i, (⟨u.val,ha⟩ : B.neighborSet r)) = e k :=
    Prod.ext h.1.symm (Subtype.ext h.2.symm)
  refine ⟨ha,?_⟩
  simp only [point, ne_eq,not_true_eq_false,dite_false,dite_eq_left ha,eq,Equiv.symm_apply_apply]

theorem projected (i : I) (x y : X r) (h : (build e).Adj x y)
    (hn : project r i x ≠ project r i y) :
    B.Adj (project r i x) (project r i y) ∧
    point e i (project r i x) (project r i y) = x ∧
    point e i (project r i y) (project r i x) = y := by
  rcases x with k|⟨j,u⟩ <;> rcases y with l|⟨a,v⟩ <;>
    simp only [build,rel] at h
  · exact (hn rfl).elim
  · by_cases hi : i = a
    · subst a
      obtain ⟨he,hs⟩ := atSocket e (u := v) (k := k) h
      simp only [project,ite_true]
      exact ⟨he,hs,by simp [point,v.property]⟩
    · exact (hn (by simp [project,hi])).elim
  · by_cases hi : i = j
    · subst j
      obtain ⟨he,hs⟩ := atSocket e (u := u) (k := l) h
      simp only [project,ite_true]
      exact ⟨he.symm,by simp [point,u.property],hs⟩
    · exact (hn (by simp [project,hi])).elim
  · obtain ⟨rfl,he⟩ := h
    by_cases hi : i = j
    · subst j
      simp [project,point,u.property,v.property,he]
    · exact (hn (by simp [project,hi])).elim

noncomputable def lift (i : I) : Sym2 V → Sym2 (X r) :=
  Sym2.lift ⟨fun v w => s(point e i v w, point e i w v),fun _ _ => Sym2.eq_swap⟩

theorem shortConstant [B.LocallyFinite] (hb : B.IsRegularOfDegree 3)
    (hg : ∀ v (q : B.Walk v v), q.IsCycle → 17 ≤ q.length)
    {x : X r} (p : (build e).Walk x x) (hp : p.IsCycle) (hl : p.length < 17)
    (i : I) : ∀ z ∈ p.support, project r i z = project r i x := by
  apply Contract.collapse hb hg _ (lift e i) _ p hp hl
  intro a b h hn
  obtain ⟨ha,u,v⟩ := projected e i a b h hn
  exact ⟨ha,congrArg₂ Sym2.mk u v⟩

end Garcia.Sharp
