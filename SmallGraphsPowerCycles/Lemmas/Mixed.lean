module
public import SmallGraphsPowerCycles.Lemmas.VariableWindow
@[expose] public section
namespace Garcia.Exoo
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles
open scoped Classical in
theorem cubic : B.IsRegularOfDegree 3 := by
  intro x
  have e : B.neighborFinset x = (nbr x).toFinset := by
    ext; rw [mem_neighborFinset,List.mem_toFinset]; rfl
  rw [← card_neighborFinset_eq_degree,e]
  exact (show ∀ v : V, (nbr v).toFinset.card = 3 by decide +kernel) x

/-- Six isolated labels at vertex zero allow the same type throughout.
The active vertices are the single bare vertex and eleven H₇ copies. -/
def H (x : V) : SimpleGraph (Fin 7) := if x = 0 then ⊥ else seven
def Valid (u : U) := u 0 = 0 ∧ ∀ x, x ≠ 0 → u x ∈ nbr x
def lo (u : U) (t : Turn V) : ℕ :=
  if t.2.1 = 0 then 1 else if u t.2.1 = t.1 ∨ u t.2.1 = t.2.2 then 3 else 4
def hi (t : Turn V) : ℕ := if t.2.1 = 0 then 1 else 7
def G (u : U) := replaceGraph B H (prt u)
def Forbidden (n : ℕ) := n = 4 ∨ n = 8 ∨ n = 16
def Works (u : U) := Valid u ∧ ∀ n, Forbidden n → ¬hasCycle (G u) n

private theorem localPort (u : U) (hu : Valid u) (x a b : V) (hx : x ≠ 0)
    (ha : B.Adj x a) (hb : B.Adj x b) (h : a ≠ b) :
    prt u x a ≠ prt u x b ∧
    (prt u x a = 0 ∨ prt u x a = 1 ∨ prt u x a = 2) ∧
    (prt u x b = 0 ∨ prt u x b = 1 ∨ prt u x b = 2) := by
  have test : ∀ x : V, x ≠ 0 → ∀ y ∈ nbr x, ∀ a ∈ nbr x, ∀ b ∈ nbr x, a ≠ b →
      prt (fun _ => y) x a ≠ prt (fun _ => y) x b ∧
      (prt (fun _ => y) x a = 0 ∨ prt (fun _ => y) x a = 1 ∨ prt (fun _ => y) x a = 2) ∧
      (prt (fun _ => y) x b = 0 ∨ prt (fun _ => y) x b = 1 ∨ prt (fun _ => y) x b = 2) := by decide +kernel
  exact test x hx _ (hu.2 x hx) a ha b hb h

private theorem reversePath {a b : Fin 7} {n : ℕ} :
    hasPathLength seven a b n ↔ hasPathLength seven b a n := by
  constructor <;> rintro ⟨p,hp,rfl⟩ <;> exact ⟨p.reverse,hp.reverse,length_reverse p⟩

theorem spans {u : U} (hu : Valid u) : Spans B H (prt u) (lo u) hi := by
  intro x a b ha hb h
  refine ⟨by simp [lo]; split_ifs <;> omega,by simp [lo,hi]; split_ifs <;> omega,?_⟩
  intro n
  by_cases hx : x = 0
  · simp [H,prt,lo,hi,hx]
    constructor
    · rintro ⟨p,_,rfl⟩
      cases p with
      | nil => simp
      | cons e => exact False.elim e
    · intro h
      have : n = 0 := by omega
      subst n; exact ⟨.nil,by simp,rfl⟩
  have hz (v : V) : prt u x v = 0 ↔ u x = v := by
    by_cases e : u x = v
    · simp [prt,e]
    simp [prt,hx,e]; split <;> simp
  obtain ⟨hne,h₁,h₂⟩ := localPort u hu x a b hx ha hb h
  obtain ⟨_,_,huv,huw,hvw,_⟩ := gadgetSpectra n
  have hvu := reversePath.trans huv
  have hwu := reversePath.trans huw
  have hwv := reversePath.trans hvw
  simp only [H,lo,hi,ite_eq_right hx,← hz]
  rcases h₁ with e|e|e <;> rcases h₂ with f|f|f <;>
    simp [e, f, huv, huw, hvw, hvu, hwu, hwv] at hne ⊢ <;> omega

open scoped Classical in
theorem spectrum {u : U} (hu : Valid u) (n : ℕ) (hn : Forbidden n) :
    hasCycle (G u) n ↔ ∃ l ts, Tour B l ts ∧ total (lo u) ts ≤ n ∧ n ≤ total hi ts := by
  rw [G,windowLemma _ _ _ cubic,exactRange (spans hu)]
  refine or_iff_right ?_
  rintro ⟨x,h⟩
  unfold H at h
  split at h
  · obtain ⟨_,p,hp,_⟩ := h
    exact p.adj_snd hp.not_nil
  · rw [(gadgetSpectra _).1] at h
    unfold Forbidden at hn;omega
end Garcia.Exoo
