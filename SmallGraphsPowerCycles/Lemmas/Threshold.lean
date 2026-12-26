module
public import SmallGraphsPowerCycles.Lemmas.SharpResult
public section
namespace Garcia
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles
open scoped Classical
variable {V : Type} [Fintype V] {B : SimpleGraph V} {P : V → V → Fin 15}

/-- For a finite cubic base with bijective H₁₅ wiring, if the expansion avoids cycles of lengths 2^m for 0 ≤ m ≤ 6, every base cycle has length at least 11. -/
theorem girthNecessary (hb : B.IsRegularOfDegree 3) (hp : Wiring B P)
    (h : Avoids (replaceGraph B (fun _ => fifteen) P) 6)
    (x : V) (p : B.Walk x x) (hc : p.IsCycle) : 11 ≤ p.length := by
  have hl := hc.three_le_length
  cases p with
  | nil => simp at hl
  | @cons y z _ he q =>
    rw [length_cons] at hl ⊢
    have forbid (m : ℕ) (hm : m ≤ 6) (hlo : 6*(q.length+1) ≤ 2^m)
        (hhi : 2^m ≤ 15*(q.length+1)) : False := by
      apply h.2 m hm
      apply (windowLemma B _ _ hb _).mpr
      exact .inr ((exactWindow hp _).mpr ⟨_,_,⟨_,_,he,q,hc,rfl,rfl⟩,by omega,by omega,hhi⟩)
    by_contra hh
    by_cases a : q.length+1 ≤ 5
    · exact forbid 5 (by decide) (by omega) (by omega)
    · exact forbid 6 (by decide) (by omega) (by omega)

end Garcia
