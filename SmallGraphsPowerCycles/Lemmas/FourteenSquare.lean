module
public import SmallGraphsPowerCycles.Lemmas.Cubicity
public import SmallGraphsPowerCycles.Lemmas.Active
@[expose] public section
namespace Garcia.FourteenSquare
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles Library Census
abbrev V := Fin 14
/-- Split old H₇ copy 10 into two triangles, v,a,c at 10 and w,b,d at 12,
and the bare u at 13. The other bare vertex is 0. Entries in the three
columns specify which neighbour faces each port, in order 0,1,2. -/
def first : V → V := ![1,0,1,4,9,8,1,5,3,7,0,5,11,4]
def second : V → V := ![10,2,3,2,3,7,8,2,5,4,12,0,10,10]
def third : V → V := ![11,6,7,8,13,11,9,9,6,6,13,12,13,12]
def nbr (i : V) := [first i,second i,third i]
def B : SimpleGraph V where
  Adj i j := j ∈ nbr i
  symm := ⟨fun {i j} h => (show ∀ a : V, ∀ b ∈ nbr a, a ∈ nbr b by decide +kernel) i j h⟩
  loopless := ⟨show ∀ i, i ∉ nbr i by decide +kernel⟩

def d (i : V) : K := if i = 10 ∨ i = 12 then 1 else if i = 0 ∨ i = 13 then 0 else 2
def P (i j : V) : Fin 7 := if j = first i then 0 else if j = second i then 1 else 2

open scoped Classical in
theorem baseCubic : B.IsRegularOfDegree 3 := by
  intro i
  have h : B.neighborFinset i = (nbr i).toFinset := by
    ext; rw [mem_neighborFinset,List.mem_toFinset]; rfl
  rw [← card_neighborFinset_eq_degree,h]
  exact (show ∀ v : V, (nbr v).toFinset.card = 3 by decide +kernel) i

theorem wiring : Wire7 B P := by
  have full : ∀ x : V, ∀ z : Fin 7, z = 0 ∨ z = 1 ∨ z = 2 →
      ∃ y : V, y ∈ nbr x ∧ P x y = z := by decide +kernel
  have image : ∀ x : V, ∀ y ∈ nbr x, P x y = 0 ∨ P x y = 1 ∨ P x y = 2 := by decide +kernel
  have inj : ∀ x : V, ∀ y ∈ nbr x, ∀ z ∈ nbr x, P x y = P x z → y = z := by decide +kernel
  intro x
  refine ⟨?_,fun y hy z hz => inj x y hy z hz,?_⟩
  · intro y hy; simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using image x y hy
  · intro z hz
    exact full x z (by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff] using hz)

theorem arrangement :
    (List.finRange 14).map d = [0,2,2,2,2,2,2,2,2,2,1,2,1,0] ∧
    [d 0,d 10,d 12,d 11] = [0,1,1,2] ∧
    [atPort d P 10 0,atPort d P 10 12,atPort d P 10 13] = [0,1,2] ∧
    [atPort d P 12 11,atPort d P 12 10,atPort d P 12 13] = [0,1,2] ∧
    [atPort d P 11 5,atPort d P 11 0,atPort d P 11 12] = [0,1,2] := by decide +kernel

theorem square : ∃ p : B.Walk 0 0, p.IsCycle ∧ p.length = 4 ∧
    p.support = [0,10,12,11,0] := by
  have h₁ : B.Adj 0 10 := by change (10 : V) ∈ nbr 0; decide
  have h₂ : B.Adj 10 12 := by change (12 : V) ∈ nbr 10; decide
  have h₃ : B.Adj 12 11 := by change (11 : V) ∈ nbr 12; decide
  have h₄ : B.Adj 11 0 := by change (0 : V) ∈ nbr 11; decide
  refine ⟨cons h₁ (cons h₂ (cons h₃ (cons h₄ nil))),?_,rfl,rfl⟩
  apply isCycle_iff_isPath_tail_and_le_length.mpr
  constructor
  · rw [isPath_def]
    change ([10,12,11,0] : List V).Nodup
    decide
  · exact Nat.le_succ _

abbrev New := ↥(live d)
abbrev Old := ↥Exoo.active
def F (i : V) (a : Fin 7) : Exoo.V × Fin 7 :=
  if i = 10 then (10,![1,3,5,0,0,0,0] a)
  else if i = 12 then (10,![2,4,6,0,0,0,0] a)
  else if i = 13 then (10,0)
  else (⟨i.val%12,by omega⟩,a)

def J (i : Exoo.V) (a : Fin 7) : V × Fin 7 :=
  if i = 10 then ![(13,0),(10,0),(12,0),(10,1),(12,1),(10,2),(12,2)] a
  else (i.castLE (by decide),a)

def undo (s : New) : Old :=
  ⟨F s.val.1 s.val.2, (show ∀ i a, a.val < size (d i) → F i a ∈ Exoo.active by
    decide +kernel) _ _ s.property⟩

def redo (s : Old) : New :=
  ⟨J s.val.1 s.val.2, (show ∀ i a, (i,a) ∈ Exoo.active → J i a ∈ live d by
    decide +kernel) _ _ s.property⟩

theorem inverse : (∀ s : New, redo (undo s) = s) ∧ (∀ t : Old, undo (redo t) = t) := by
  decide +kernel

section
local instance decH (i : Exoo.V) : DecidableRel (Exoo.H i).Adj := by
  unfold Exoo.H
  split
  · infer_instance
  · intro j k
    unfold seven
    rw [SimpleGraph.fromRel_adj]
    infer_instance
local instance decG : DecidableRel (Exoo.actual Exoo.selected).Adj := by
  intro z w
  change Decidable ((z.val.1 = w.val.1 ∧ (Exoo.H z.val.1).Adj z.val.2 w.val.2) ∨
    (w.val.1 ∈ Exoo.nbr z.val.1 ∧ z.val.2 = Exoo.prt Exoo.selected z.val.1 w.val.1 ∧
      w.val.2 = Exoo.prt Exoo.selected w.val.1 z.val.1))
  infer_instance
local instance decInner (i : V) : DecidableRel (graph (d i)).Adj := by
  intro j k
  unfold graph
  rw [SimpleGraph.fromRel_adj]
  infer_instance
local instance decAdj : DecidableRel (expand B d P).Adj := by
  intro s t
  change Decidable ((s.val.1 = t.val.1 ∧ (graph (d s.val.1)).Adj s.val.2 t.val.2) ∨
    (t.val.1 ∈ nbr s.val.1 ∧ s.val.2 = atPort d P s.val.1 t.val.1 ∧
      t.val.2 = atPort d P t.val.1 s.val.1))
  infer_instance

set_option maxHeartbeats 2400000 in
theorem allEdges : ∀ s t : New, (expand B d P).Adj s t ↔
    (Exoo.actual Exoo.selected).Adj (undo s) (undo t) := by decide +kernel
end

def iso : expand B d P ≃g Exoo.actual Exoo.selected where
  toFun := undo
  invFun := redo
  left_inv := inverse.1
  right_inv := inverse.2
  map_rel_iff' := (allEdges _ _).symm

theorem recovery : ∃ f : expand B d P ≃g Exoo.actual Exoo.selected,
    (∀ y, f y = undo y) ∧ (∀ z, f.symm z = redo z) :=
  ⟨iso,fun _ => rfl,fun _ => rfl⟩

theorem avoids (n : ℕ) (hn : n = 4 ∨ n = 8 ∨ n = 16) :
    ¬hasCycle (expand B d P) n := by
  rintro ⟨y,p,hp,rfl⟩
  apply Exoo.positive.2 _ hn
  apply (Exoo.faithful _ _).mp
  exact ⟨_,p.map iso.toHom,hp.map (show Function.Injective iso.toHom from iso.injective),
    length_map ..⟩

open scoped Classical in
theorem witness :
    Fintype.card V = 14 ∧ B.IsRegularOfDegree 3 ∧
    (∃ p : B.Walk 0 0, p.IsCycle ∧ p.length = 4 ∧ p.support = [0,10,12,11,0]) ∧
    Wire7 B P ∧ Nonempty (expand B d P ≃g Exoo.actual Exoo.selected) ∧
    Fintype.card (live d) = 78 ∧ (expand B d P).IsRegularOfDegree 3 ∧ safe (expand B d P) :=
  ⟨by decide,baseCubic,square,wiring,⟨iso⟩,(Fintype.card_congr iso.toEquiv).trans Exoo.cardActive,
    Census.cubic B d P wiring,avoids 4 (by decide),avoids 8 (by decide),avoids 16 (by decide)⟩
end Garcia.FourteenSquare
