module
public import SmallGraphsPowerCycles.Lemmas.Cubicity
public import SmallGraphsPowerCycles.Lemmas.Witness
@[expose] public section
namespace Garcia.Census
open SimpleGraph SmallGraphsPowerCycles Library
open scoped Classical

/-- Among §6 expansions of nonempty cubic bases of order at most 12, the smallest expansion without 4-, 8- or 16-cycles has 78 vertices. -/
theorem optimum : IsLeast {m | attainable m} 78 := by
  constructor
  · exact ⟨Exoo.V,inferInstance,inferInstance,Exoo.B,design,layout,
      by decide,Exoo.cubic,wiring,attained⟩
  · rintro _ ⟨V,fv,nv,B,d,P,hc,hb,hp,rfl,hs⟩
    exact (lower B d P hb hc hp hs).2.1

/-- Among nonempty cubic bases of order at most 12 admitting a §6 expansion on 78 vertices without 4-, 8- or 16-cycles, the base is unique up to isomorphism. -/
theorem uniqueBase :
    SplitPetersen Exoo.B ∧ Exoo.B.IsRegularOfDegree 3 ∧ Wire7 Exoo.B layout ∧
    (expand Exoo.B design layout).IsRegularOfDegree 3 ∧
    Fintype.card (live design) = 78 ∧ safe (expand Exoo.B design layout) ∧
    ∀ (V : Type) [Fintype V] [Nonempty V] (B : SimpleGraph V)
      (d : V → K) (P : V → V → Fin 7),
      Fintype.card V ≤ 12 → B.IsRegularOfDegree 3 → Wire7 B P →
      safe (expand B d P) → Fintype.card (live d) = 78 → Nonempty (B ≃g Exoo.B) :=
  ⟨splitBase,Exoo.cubic,wiring,cubic _ _ _ wiring,attained.1,attained.2,
    fun _ _ _ B d P hc hb hp hs => (lower B d P hb hc hp hs).2.2⟩

/-- A nonempty cubic base of order at most 12 admitting a §6 expansion without 4-, 8- or 16-cycles has no square. -/
theorem noSquare {V : Type} [Fintype V] [Nonempty V] (B : SimpleGraph V)
    (d : V → K) (P : V → V → Fin 7)
    (hc : Fintype.card V ≤ 12) (hb : B.IsRegularOfDegree 3) (hp : Wire7 B P)
    (hs : safe (expand B d P)) : ¬hasCycle B 4 := (lower B d P hb hc hp hs).1
end Garcia.Census
