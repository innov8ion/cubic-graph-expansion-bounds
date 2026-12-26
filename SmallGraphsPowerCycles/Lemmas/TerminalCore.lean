module
public import SmallGraphsPowerCycles.Lemmas.SatBridge
public import SmallGraphsPowerCycles.Defs
public import Mathlib.Order.PiLex
public import Mathlib.Data.Fintype.Perm
@[expose] public section
namespace Garcia.Terminal
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles TinyRup
open scoped Classical
variable {n : ℕ} [NeZero n]
def Sizes (t : ℕ) (G : SimpleGraph (Fin n)) := ∀ x, G.degree x = if x.val < t then 2 else 3
def Preserves (t : ℕ) (p : Equiv.Perm (Fin n)) := ∀ x, (p x).val < t ↔ x.val < t
variable (t : ℕ)
def Ordered (G : SimpleGraph (Fin n)) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j : Fin n, (i.val < t ↔ j.val < t) → i < j → ∀ k : Fin n, k ≠ i → k ≠ j →
    ¬ G.Adj (p i) (p k) → G.Adj (p j) (p k) →
    ∃ t < k, t ≠ i ∧ t ≠ j ∧ G.Adj (p i) (p t) ∧ ¬ G.Adj (p j) (p t)

omit [NeZero n] in
/-- For a graph on Fin n, order the rows within each of the two label classes
by maximizing the adjacency matrix over permutations preserving the classes. -/
theorem orderExists (G : SimpleGraph (Fin n)) : ∃ p, Preserves t p ∧ Ordered t G p := by
  let A := fun (p : Equiv.Perm (Fin n)) (x y : Fin n) =>
    if G.Adj (p x) (p y) then (1:ℕ) else 0
  let score := fun p => toLex (fun x => toLex (A p x))
  let good := Finset.univ.filter (Preserves (n := n) t)
  obtain ⟨p,hp,maximal⟩ := Finset.exists_max_image good score
    ⟨Equiv.refl _,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => Iff.rfl⟩⟩
  have hr := (Finset.mem_filter.mp hp).2
  refine ⟨p,hr,?_⟩
  intro i j same hij k ki kj no yes
  let S := Finset.univ.filter (fun t => t ≠ i ∧ t ≠ j ∧ ¬ G.Adj (p i) (p t) ∧ G.Adj (p j) (p t))
  have km : k ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ki,kj,no,yes⟩
  obtain ⟨l,hm,hmin⟩ := Finset.exists_min_image S id ⟨k,km⟩
  obtain ⟨li,lj,ni,yj⟩ := (Finset.mem_filter.mp hm).2
  by_contra bad
  have prev (v : Fin n) (hv : v < l) (vi : v ≠ i) (vj : v ≠ j) : A p i v = A p j v := by
    by_cases h : G.Adj (p i) (p v)
    · have hs : G.Adj (p j) (p v) := by
        by_contra hn
        exact bad ⟨v,lt_of_lt_of_le hv (hmin _ km),vi,vj,h,hn⟩
      simp [A,h,hs]
    · have hs : ¬ G.Adj (p j) (p v) := fun hj =>
        (not_le.mpr hv) (hmin v (Finset.mem_filter.mpr ⟨Finset.mem_univ _,vi,vj,h,hj⟩))
      simp [A,h,hs]
  let q := (Equiv.swap i j).trans p
  have qi : q i = p j := by simp [q]
  have qj : q j = p i := by simp [q]
  have fixed (v : Fin n) (vi : v ≠ i) (vj : v ≠ j) : q v = p v := by
    simp [q, Equiv.swap_apply_of_ne_of_ne vi vj]
  have symmetric (s : Equiv.Perm (Fin n)) (x y : Fin n) : A s x y = A s y x := by
    unfold A; rw [G.adj_comm (u := s x) (v := s y)]
  have diff : A p i l < A q i l := by simp [A,qi,fixed _ li lj,ni,yj]
  have row (v : Fin n) (vi : v < i) (vl : v < l) : toLex (A p v) = toLex (A q v) := by
    have vj := vi.trans hij
    have eq := prev v vl vi.ne vj.ne
    rw [symmetric p i v, symmetric p j v] at eq
    apply congrArg toLex
    funext w
    have fv := fixed v vi.ne vj.ne
    by_cases wi : w = i
    · subst w; simpa [A,fv,qi] using eq
    by_cases wj : w = j
    · subst w; simpa [A,fv,qj] using eq.symm
    simp [A,fv,fixed w wi wj]
  have hq : Preserves t q := by
    intro v
    by_cases a : v = i
    · subst v; rw [qi,hr]; exact same.symm
    by_cases b : v = j
    · subst v; rw [qj,hr]; exact same
    rw [fixed v a b,hr]
  apply (not_lt.mpr (maximal q (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hq⟩)))
  rcases lt_or_gt_of_ne li with h|h
  · refine ⟨l,fun v vl => row v (vl.trans h) vl,i,?_,?_⟩
    · intro v vi
      change A p l v = A q l v
      simp [A,fixed l li lj,fixed v vi.ne (vi.trans hij).ne]
    · change A p l i < A q l i; rw [symmetric p l i, symmetric q l i]; exact diff
  · refine ⟨i,fun v vi => row v vi (vi.trans h),l,?_,diff⟩
    intro v vl
    change A p i v = A q i v
    by_cases vi : v = i
    · subst v; simp [A]
    by_cases vj : v = j
    · subst v; rw [symmetric q i j]; simp [A,qj,qi]
    simpa [A,qi,fixed v vi vj] using prev v vl vi vj
def lexClause (i j k : Fin n) (c : ℕ) :=
  decide ((i.val < t ↔ j.val < t) ∧ i < j ∧ k ≠ i ∧ k ≠ j) &&
  c.testBit (idx j k + 1) && c.testBit (idx i k) &&
  (List.finRange n).all fun t => decide (t ≥ k ∨ t = i ∨ t = j) || c.testBit (idx i t)

theorem lexSound {G : SimpleGraph (Fin n)} {p : Equiv.Perm (Fin n)}
    (hp : Ordered t G p) (i j k : Fin n) (c : ℕ) (h : lexClause t i j k c = true) : Sat (bits G p) c := by
  simp only [lexClause,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hi,hij,hki,hkj⟩,neg⟩,pos⟩,earlier⟩ := h
  by_cases a : G.Adj (p j) (p k)
  · by_cases b : G.Adj (p i) (p k)
    · exact ⟨_,pos,bits_pos b⟩
    obtain ⟨t,hlt,hti,htj,he,_⟩ := hp i j hi hij k hki hkj b a
    have ht := earlier t (List.mem_finRange _)
    rw [Bool.or_eq_true,decide_eq_true_eq] at ht
    exact ⟨_,ht.resolve_left (by omega),bits_pos he⟩
  · exact ⟨_,neg,bits_neg a⟩

def eight (x y z w r t u v : Fin n) (c : Nat) : Bool :=
  decide ([y,z,w,r,t,u,v,x].Nodup) &&
    c.testBit (idx x y + 1) && c.testBit (idx y z + 1) &&
    c.testBit (idx z w + 1) && c.testBit (idx w r + 1) &&
    c.testBit (idx r t + 1) && c.testBit (idx t u + 1) &&
    c.testBit (idx u v + 1) && c.testBit (idx v x + 1)

theorem eight_sound {G : SimpleGraph (Fin n)} (hn : ¬hasCycle G 8) (p : Equiv.Perm (Fin n))
    (x y z w r t u v : Fin n) (c : Nat) (ok : eight x y z w r t u v c) : Sat (bits G p) c := by
  simp only [eight, Bool.and_eq_true, decide_eq_true_eq] at ok
  rcases ok with ⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩
  by_contra h
  have edge {i j} (hb : c.testBit (idx i j + 1) = true) : G.Adj (p i) (p j) :=
    Classical.byContradiction (fun he => h ⟨_,hb,bits_neg he⟩)
  apply hn
  refine ⟨p x, .cons (edge h1) (.cons (edge h2) (.cons (edge h3) (.cons (edge h4)
    (.cons (edge h5) (.cons (edge h6) (.cons (edge h7) (.cons (edge h8) .nil))))))), ?_, rfl⟩
  apply isCycle_iff_isPath_tail_and_le_length.mpr
  refine ⟨?_, by simp⟩
  rw [isPath_def]
  exact h0.map p.injective


def cap (t : ℕ) (i : Fin n) := if i.val < t then 2 else 3
def off (i : Fin n) (c : ℕ) := (List.finRange n).filter fun j => i != j && !c.testBit (idx i j)
def onN (i : Fin n) (c : ℕ) := (List.finRange n).filter fun j => c.testBit (idx i j + 1)
def countOK (t : ℕ) (i : Fin n) (c : ℕ) : Bool :=
  decide ((off i c).length < cap t i) || decide (cap t i < (onN i c).length)

theorem count_sound {t} {G : SimpleGraph (Fin n)} {p : Equiv.Perm (Fin n)}
    (h : Sizes t G) (hp : Preserves t p) (i : Fin n) (c : ℕ)
    (hc : countOK t i c = true) : Sat (bits G p) c := by
  have deg : (G.neighborFinset (p i)).card = cap t i := by
    rw [card_neighborFinset_eq_degree,h,cap]; have := hp i; split_ifs <;> omega
  by_contra hn
  simp only [countOK,Bool.or_eq_true,decide_eq_true_eq] at hc
  rcases hc with a|a
  · have sub : G.neighborFinset (p i) ⊆ (off i c).toFinset.image p := by
      intro v hv
      obtain ⟨j,rfl⟩ := p.surjective v
      have hj := (mem_neighborFinset ..).mp hv
      have no : c.testBit (idx i j) ≠ true := fun e => hn ⟨_,e,bits_pos hj⟩
      have ne : i ≠ j := fun e => hj.ne (congrArg p e)
      exact Finset.mem_image.mpr ⟨j,by simp [off,ne,no],rfl⟩
    have hle := ((Finset.card_le_card sub).trans Finset.card_image_le).trans (List.toFinset_card_le ..)
    omega
  · have sub : (onN i c).toFinset.image p ⊆ G.neighborFinset (p i) := by
      intro v hv
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hv
      have ok := (List.mem_filter.mp (List.mem_toFinset.mp hj)).2
      apply (mem_neighborFinset ..).mpr
      exact Classical.byContradiction fun he => hn ⟨_,ok,bits_neg he⟩
    have hle := Finset.card_le_card sub
    have nd : (onN i c).Nodup := (List.nodup_finRange _).filter _
    rw [Finset.card_image_of_injective _ p.injective,List.toFinset_card_of_nodup nd] at hle
    omega

def ok (n : ℕ) [NeZero n] (t : ℕ) (s c : ℕ) :=
  let k := s/1048576
  let x := readV n (s%32)
  let y := readV n (s/32%32)
  let z := readV n (s/1024%32)
  let w := readV n (s/32768%32)
  let v := fun i => readV n ((s >>> (5*i))%32)
  if k = 1 then countOK t x c else
  if k = 6 then countOK t (readV n (s%16)) c else
  if k = 2 then decide (x ≠ z ∧ y ≠ w) &&
    c.testBit (idx x y + 1) && c.testBit (idx y z + 1) &&
    c.testBit (idx z w + 1) && c.testBit (idx w x + 1) else
  if k = 4 then lexClause t y (readV n (s/32%32+1)) x c else
  eight (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) c

def checked (n : ℕ) [NeZero n] (t : ℕ) (b : ℕ)
    (src db : ℕ → ℕ) :=
  (List.range b).all fun i => ok n t (src i) (db i)

theorem force {t b : ℕ} {src db : ℕ → ℕ}
    (inputs : checked n t b src db = true) (proof : Refuted db b)
    (G : SimpleGraph (Fin n)) (hd : Sizes t G) : hasCycle G 4 ∨ hasCycle G 8 := by
  by_contra! bad
  obtain ⟨h4,h8⟩ := bad
  obtain ⟨p,hp,hl⟩ := orderExists t G
  apply proof (bits G p) (bits_consistent G p)
  intro i hi
  have h := List.all_eq_true.mp inputs i (List.mem_range.mpr hi)
  dsimp only [ok] at h
  split at h
  · exact count_sound hd hp _ _ h
  split at h
  · exact count_sound hd hp _ _ h
  have edge {x y : Fin n} (he : (db i).testBit (idx x y + 1) = true)
      (hn : ¬Sat (bits G p) (db i)) : G.Adj (p x) (p y) :=
    Classical.byContradiction fun e => hn ⟨_,he,bits_neg e⟩
  split at h
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hx,hy⟩,a⟩,b⟩,d⟩,e⟩ := h
    by_contra hn
    exact h4 (cycle4 (edge a hn) (edge b hn) (edge d hn) (edge e hn) (p.injective.ne hx) (p.injective.ne hy))
  split at h
  · exact lexSound t hl _ _ _ _ h
  · exact eight_sound h8 p _ _ _ _ _ _ _ _ _ h
end Garcia.Terminal

namespace Garcia.Terminal
open SimpleGraph SmallGraphsPowerCycles
open scoped Classical
variable {n t : ℕ}

/-- An n-vertex graph of degree two on S and three elsewhere is isomorphic to a graph on Fin n in which the first |S| labels correspond exactly to S. -/
theorem labelFree {V : Type} [Fintype V] (G : SimpleGraph V) (hn : Fintype.card V = n)
    (S : Finset V) (ht : S.card = t) (hd : ∀ x, G.degree x = if x ∈ S then 2 else 3) :
    ∃ H : SimpleGraph (Fin n), Sizes t H ∧ ∃ f : H ≃g G, ∀ i, (f i ∈ S ↔ i.val < t) := by
  let e := (Fintype.equivFinOfCardEq hn).symm
  let s : Fin t ≃ ↥S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans ht)).symm
  have le : t ≤ n := by rw [← ht,← hn]; exact Finset.card_le_univ _
  obtain ⟨p,hp⟩ := Equiv.Perm.exists_extending_pair (fun j => e (Fin.castLE le j))
    (fun j => (s j).val) (e.injective.comp (Fin.castLE_injective le)) (Subtype.val_injective.comp s.injective)
  let f := e.trans p
  have he (i : Fin n) : f i ∈ S ↔ i.val < t := by
    constructor
    · intro h
      obtain ⟨j,hj⟩ := s.surjective ⟨_,h⟩
      have eq : f (Fin.castLE le j) = f i := (hp j).trans (congrArg Subtype.val hj)
      rw [← f.injective eq]
      exact j.isLt
    · intro h
      have eq : f i = (s ⟨i.val,h⟩).val := hp ⟨i.val,h⟩
      rw [eq]; exact Subtype.property _
  let g := Iso.comap f G
  refine ⟨_,?_,g,he⟩
  intro i
  have aux {H : SimpleGraph (Fin n)} (k : H ≃g G) : H.degree i = G.degree (k i) := (k.degree_eq i).symm
  rw [aux g,hd]
  change (if f i ∈ S then 2 else 3) = _
  simp only [he]

theorem liftCycle {V : Type} {H : SimpleGraph (Fin n)} {G : SimpleGraph V}
    (e : H ≃g G) {m : ℕ} (h : hasCycle H m) : hasCycle G m := by
  obtain ⟨x,q,hq,hℓ⟩ := h
  exact ⟨_,q.map e.toHom,hq.map (show Function.Injective e.toHom from e.injective),
    (Walk.length_map ..).trans hℓ⟩

theorem transfer [NeZero n]
    (forced : ∀ H : SimpleGraph (Fin n), Sizes t H → hasCycle H 4 ∨ hasCycle H 8)
    {V : Type} [Fintype V] (G : SimpleGraph V) (hn : Fintype.card V = n)
    (T : Finset V) (ht : T.card = t) (hd : ∀ x, G.degree x = if x ∈ T then 2 else 3) :
    hasCycle G 4 ∨ hasCycle G 8 := by
  obtain ⟨H,hH,e,_⟩ := labelFree G hn T ht hd
  exact (forced H hH).imp (liftCycle e) (liftCycle e)
end Garcia.Terminal
