module
public import SmallGraphsPowerCycles.Lemmas.Cut
@[expose] public section
namespace Garcia.Library
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles
/-- Compute neighbours from both orientations of each edge. -/
private def near {V : Type} [DecidableEq V] (es : List (V × V)) (x : V) : List V :=
  (((es.filter fun e => e.1 == x).map Prod.snd) ++
    ((es.filter fun e => e.2 == x).map Prod.fst)).filter (fun y => x != y)

private theorem near_iff {V : Type} [DecidableEq V] (es : List (V × V)) (x y : V) :
    y ∈ near es x ↔ (SimpleGraph.fromRel fun a b => (a,b) ∈ es).Adj x y := by
  simp [near, List.mem_filter, List.mem_map, SimpleGraph.fromRel_adj, Prod.exists, and_assoc]
  grind

/-- Search for a walk of prescribed length. The list contains earlier arrivals
in reverse order. For a path, include the starting vertex in the initial list.
For a cycle, start with an empty list to allow a final return. -/
private def reaches {V : Type} [DecidableEq V] (es : List (V × V)) (y : V) :
    ℕ → V → List V → Bool
  | 0, x, _ => x == y
  | n+1, x, seen => (near es x).any fun z =>
      decide (z ∉ seen) && reaches es y n z (z :: seen)

private theorem support_front {V : Type} {G : SimpleGraph V} {x y : V} (p : G.Walk x y) :
    x :: p.support.tail = p.support := by
  cases p <;> rfl

private theorem gather {V : Type} {G : SimpleGraph V} {x y : V}
    (p : G.Walk x y) (seen : List V) :
    p.support.reverse ++ seen = p.support.tail.reverse ++ x :: seen := by
  rw [← support_front p, List.reverse_cons, List.append_assoc]
  rfl

private theorem reaches_iff {V : Type} [DecidableEq V] (es : List (V × V))
    (x y : V) (n : ℕ) (seen : List V) (hs : seen.Nodup) :
    reaches es y n x seen = true ↔
      ∃ p : (SimpleGraph.fromRel fun a b => (a,b) ∈ es).Walk x y, p.length = n ∧
        (p.support.tail.reverse ++ seen).Nodup := by
  induction n generalizing x seen with
  | zero =>
    rw [reaches, beq_iff_eq]
    constructor
    · rintro rfl
      exact ⟨.nil, rfl, hs⟩
    · rintro ⟨p, hp, _⟩
      cases p with
      | nil => rfl
      | cons _ _ => simp at hp
  | succ n ih =>
    rw [reaches, List.any_eq_true]
    simp only [near_iff, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨z,hxz,hn,h⟩
      obtain ⟨q,hq,hd⟩ := (ih z (z :: seen) (List.nodup_cons.mpr ⟨hn, hs⟩)).mp h
      refine ⟨.cons hxz q, by rw [length_cons, hq], ?_⟩
      rwa [support_cons, List.tail_cons, gather]
    · rintro ⟨p,hp,hd⟩
      cases p with
      | nil => simp at hp
      | @cons x z y hxz q =>
        rw [support_cons, List.tail_cons, gather] at hd
        have h := hd.of_append_right
        exact ⟨z,hxz,(List.nodup_cons.mp h).1,(ih z (z :: seen) h).mpr
          ⟨q, by simpa using hp, hd⟩⟩

def bottom (k : K) (a b : Fin 7) :=
  if k = 0 then 1 else if k = 1 then 2 else if k = 2 ∧ a ≠ 0 ∧ b ≠ 0 then 4 else 3
set_option maxHeartbeats 680000 in
private theorem table : ∀ k : K, ∀ i j : Fin 7, i.val < 3 → j.val < 3 → i ≠ j →
    ∀ n : Fin 7, reaches (edges k) (socket k j) n.val (socket k i) [socket k i] = true ↔
      bottom k i j ≤ n.val+1 ∧ n.val+1 ≤ size k := by decide +kernel
theorem localSpec (k : K) (i j : Fin 7) (hi : i.val < 3) (hj : j.val < 3)
    (hn : i ≠ j) (n : ℕ) :
    hasPathLength (graph k) (socket k i) (socket k j) n ↔
      bottom k i j ≤ n+1 ∧ n+1 ≤ size k := by
  have step := reaches_iff (edges k) (socket k i) (socket k j) n [socket k i] (by simp)
  simp only [← List.reverse_cons, support_front, List.nodup_reverse] at step
  constructor
  · rintro ⟨p,hp,rfl⟩
    have h : p.length < 7 := by simpa using hp.length_lt
    exact (table k i j hi hj hn ⟨_,h⟩).mp (step.mpr ⟨p,rfl,(isPath_def p).mp hp⟩)
  · intro h
    have upper : size k ≤ 7 := (show ∀ k : K, size k ≤ 7 by decide) k
    obtain ⟨p,hp,hd⟩ := step.mp ((table k i j hi hj hn ⟨n,by omega⟩).mpr h)
    exact ⟨p,(isPath_def p).mpr hd,hp⟩

open scoped Classical
variable {V : Type} {B : SimpleGraph V} {P : V → V → Fin 7}
def lower (d : V → K) (P : V → V → Fin 7) (t : Turn V) :=
  bottom (d t.2.1) (P t.2.1 t.1) (P t.2.1 t.2.2)
theorem spans (d : V → K) (hp : Wire7 B P) :
    Spans B (graph ∘ d) (atPort d P) (lower d P) (fun t => size (d t.2.1)) := by
  intro x a b ha hb h
  have valid (v) (hv : B.Adj x v) : (P x v).val < 3 := by
    have := (hp x).mapsTo (show v ∈ B.neighborSet x from hv)
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at this
    rcases this with hh|hh|hh <;> rw [hh] <;> decide
  have pos : ∀ k i j, 1 ≤ bottom k i j ∧ bottom k i j ≤ size k := by decide +kernel
  exact ⟨(pos _ _ _).1,(pos _ _ _).2,localSpec _ _ _ (valid a ha) (valid b hb)
    (fun he => h ((hp x).injOn ha hb he))⟩

end Garcia.Library
