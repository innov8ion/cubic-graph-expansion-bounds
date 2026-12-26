module

public import SmallGraphsPowerCycles.Lemmas.Free10
public import SmallGraphsPowerCycles.Lemmas.Free11
public import SmallGraphsPowerCycles.Lemmas.Basis4
public import SmallGraphsPowerCycles.Lemmas.Bound
public import SmallGraphsPowerCycles.Lemmas.Active

/-! Negative controls for the certificate checkers. -/
public section
namespace Garcia.Checks

/-- Replace the first justified input with the empty clause. -/
theorem rejectEmpty :
    Terminal.ok 10 2 (Free10.src 0) 0 = false ∧
    Terminal.ok 11 3 (Free11.src 0) 0 = false ∧
    Catalog.valid 4 1 Basis4.rep (Basis4.src 0) 0 = false := by decide +kernel

/-- The checker rejects the self-reference to clause 7 in this example. -/
theorem rejectSelf :
    TinyRup.step Basis4.db (fun _ => 7 * 65536) 7 = false := by decide +kernel

/-- Replace a permutation in a representative match by a constant. -/
theorem rejectCollapse :
    Catalog.matchesCode 4 (Basis4.rep 0) 0 0 0 = false := by decide +kernel

/-- The checker rejects the walk 0–1–2–1 and the leaf citing index 1 in a one-cycle table. -/
theorem rejectCycle :
    Census.real (Basis4.rep 0) ([0, 1, 2, 1] : List (Fin 4)) = false ∧
    Census.check (Basis4.rep 0) 28 1 (fun _ => ([0, 1, 2, 3] : List (Fin 4)))
      (.hit 1) (fun _ => 0) = false := by decide +kernel

/-- Move the marked neighbour at vertex 1 from 0 to 2. -/
theorem rejectMark :
    Exoo.pass (fun x => if x = 1 then 2 else Exoo.selected x) = false := by decide +kernel

end Garcia.Checks
