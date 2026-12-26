module
public import SmallGraphsPowerCycles.Lemmas.Bound
public import SmallGraphsPowerCycles.Lemmas.Active
@[expose] public section
namespace Garcia.Census
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles Gadget
variable {n : ℕ} {V : Type} {a : ℕ}

def Outcome (B : SimpleGraph (Fin n)) := ∀ (b : Fin n → ℕ) u, Ready B b u →
  ¬hasCycle B 4 ∧ 78 ≤ ∑ x, b x ∧ ((∑ x, b x) = 78 → Nonempty (B ≃g Exoo.B))

theorem excluded (h : Bound n a (7*n)) : Outcome (decode n a) := by
  intro b u hb
  have sm : ∑ x, b x ≤ 7*n := by
    calc
      _ ≤ ∑ _x : Fin n, 7 := Finset.sum_le_sum fun x _ => by have := hb.1 x; omega
      _ = _ := by simp [mul_comm]
  exact ((not_lt_of_ge sm) (h b u hb)).elim

def Clear (a : ℕ) (n : ℕ) := ∀ i j k l : Fin n, (decode n a).Adj i j →
  (decode n a).Adj j k → (decode n a).Adj k l → (decode n a).Adj l i → i ≠ k → j = l

theorem clear_sound (h : Clear a n) : ¬hasCycle (decode n a) 4 := by
  rintro ⟨x,p,hp,hl⟩
  have last := p.adj_getVert_succ (i := 3) (by omega)
  rw [show 3 + 1 = p.length from hl.symm,p.getVert_length] at last
  have inj {i j : ℕ} (hi : i < 4) (hj : j < 4) (he : p.getVert i = p.getVert j) : i = j :=
    hp.getVert_injOn' (show i < p.length by omega) (show j < p.length by omega) he
  have he := h (p.getVert 0) (p.getVert 1) (p.getVert 2) (p.getVert 3)
    (p.adj_getVert_succ (i := 0) (by omega)) (p.adj_getVert_succ (i := 1) (by omega))
    (p.adj_getVert_succ (i := 2) (by omega)) (by rw [getVert_zero];exact last)
    (fun eq => by have := inj (by decide) (by decide) eq; omega)
  have := inj (by decide) (by decide) he
  omega

theorem other (h : Bound n a 78) (hc : Clear a n) : Outcome (decode n a) := by
  intro b u hb
  have := h b u hb
  exact ⟨clear_sound hc,by omega,by intro; omega⟩
theorem winner (h : Bound n a 77) (hc : Clear a n) (e : decode n a ≃g Exoo.B) :
    Outcome (decode n a) := by
  intro b u hb
  exact ⟨clear_sound hc,h b u hb,fun _ => ⟨e⟩⟩

theorem allBelow {p : ℕ → Prop} {k : ℕ} (h : ∀ i < k, p i) (last : p k) :
    ∀ i < k+1, p i := by
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with g|rfl
  · exact h i g
  · exact last

open scoped Classical
variable [Fintype V] {B : SimpleGraph V} {P : V → V → Fin 7}
open Library
theorem prepared {D : SimpleGraph (Fin n)} (hb : D.IsRegularOfDegree 3)
    {P : Fin n → Fin n → Fin 7} (hp : Wire7 D P) (d : Fin n → K)
    (safe : Cut.Safe D (graph ∘ d) (atPort d P)) :
    ∃ u, Ready D (size ∘ d) u := by
  have surj (x : Fin n) : ∃ y, D.Adj x y ∧ P x y = 0 :=
    (hp x).surjOn (show (0 : Fin 7) ∈ ({0,1,2} : Set (Fin 7)) by simp)
  choose u hu he using surj
  refine ⟨u,?_,hu,?_⟩
  · intro x; simp only [Function.comp_apply,size]; split_ifs <;> simp
  intro l ts ht
  have le := Cut.ordered (lower d P) (fun t => Cut.room (size ∘ d) (u t.2.1) t) ts (by
    rintro ⟨i,x,j⟩ _
    have := he x
    simp only [lower,Cut.room,Function.comp_apply,size,bottom]
    split_ifs <;> first | omega | grind)
  have miss (m : ℕ) (hm : m = 4 ∨ m = 8 ∨ m = 16)
      (hhi : m ≤ total (fun t => (size ∘ d) t.2.1) ts) : m < total (lower d P) ts := by
    by_contra! h
    exact safe m hm ((windowLemma _ _ _ hb _).mpr (.inr
      ((exactRange (Library.spans d hp) _).mpr ⟨l,ts,ht,h,hhi⟩)))
  apply le_trans _ le
  have := miss 4 (by simp)
  have := miss 8 (by simp)
  have := miss 16 (by simp)
  unfold Cut.demand; split_ifs <;> omega

def Conclusion (B : SimpleGraph V) (d : V → K) : Prop :=
  ¬hasCycle B 4 ∧ 78 ≤ ∑ x, size (d x) ∧
  ((∑ x, size (d x)) = 78 → Nonempty (B ≃g Exoo.B))

theorem transport (hb : B.IsRegularOfDegree 3) (hp : Wire7 B P) (d : V → K)
    (safe : Cut.Safe B (graph ∘ d) (atPort d P)) {D : SimpleGraph (Fin n)}
    (e : D ≃g B) (result : Outcome D) : Conclusion B d := by
  let p := fun i j => P (e i) (e j)
  let s := d ∘ e
  have hd : D.IsRegularOfDegree 3 := fun i => (e.degree_eq i).symm.trans (hb _)
  have hw : Wire7 D p := by
    intro x
    refine ⟨fun y hy => (hp (e x)).mapsTo (e.map_adj_iff.mpr hy),?_,?_⟩
    · intro y hy z hz he
      exact e.injective ((hp (e x)).injOn (e.map_adj_iff.mpr hy) (e.map_adj_iff.mpr hz) he)
    · intro y hy
      obtain ⟨z,hz,h⟩ := (hp (e x)).surjOn hy
      obtain ⟨i,rfl⟩ := e.surjective z
      exact ⟨i,e.map_adj_iff.mp hz,h⟩
  have hs : Cut.Safe D (graph ∘ s) (atPort s p) := by
    let f : replaceGraph D (graph ∘ s) (atPort s p) →g replaceGraph B (graph ∘ d) (atPort d P) :=
      ⟨fun x => (e x.1,x.2),by
        rintro ⟨x,i⟩ ⟨y,j⟩ (⟨he,h⟩ | ⟨ha,hi,hj⟩)
        · exact .inl ⟨congrArg e he,h⟩
        · exact .inr ⟨e.map_adj_iff.mpr ha,hi,hj⟩⟩
    have inj : Function.Injective f := by
      rintro ⟨x,i⟩ ⟨y,j⟩ eq
      change (e x,i) = (e y,j) at eq
      obtain ⟨h1,h2⟩ := Prod.mk.inj eq
      exact Prod.ext (e.injective h1) h2
    rintro m hm ⟨x,q,hq,rfl⟩
    exact safe _ hm ⟨_,q.map f,hq.map inj,length_map ..⟩
  obtain ⟨u,hr⟩ := prepared hd hw s hs
  obtain ⟨hn,hl,he⟩ := result _ u hr
  have eq : (∑ x, (size ∘ s) x) = ∑ x, size (d x) := e.toEquiv.sum_comp (fun x => size (d x))
  rw [eq] at hl he
  refine ⟨?_,hl,fun h => (he h).map fun g => e.symm.trans g⟩
  rintro ⟨x,q,hq,h⟩
  exact hn ⟨_,q.map e.symm.toHom,hq.map e.symm.injective,(length_map ..).trans h⟩
end Garcia.Census
