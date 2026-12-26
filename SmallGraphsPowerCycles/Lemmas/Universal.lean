module
public import SmallGraphsPowerCycles.Lemmas.Complete4
public import SmallGraphsPowerCycles.Lemmas.Complete6
public import SmallGraphsPowerCycles.Lemmas.Complete8
public import SmallGraphsPowerCycles.Lemmas.Complete10
public import SmallGraphsPowerCycles.Lemmas.Complete12
public section
namespace Garcia.Census
open SimpleGraph SmallGraphsPowerCycles Library
open scoped Classical
variable {V : Type} [Fintype V] {B : SimpleGraph V} {P : V → V → Fin 7}
theorem reduceOrder {n k : ℕ} {rep : ℕ → ℕ}
    (h : Fintype.card V = n) (hb : B.IsRegularOfDegree 3)
    (hp : Wire7 B P) (d : V → K) (hn : Cut.Safe B (graph ∘ d) (atPort d P))
    (coverage : ∀ G : SimpleGraph (Fin n), G.IsRegularOfDegree 3 →
       ∃ i < k, Nonempty (G ≃g Gadget.decode n (rep i)))
    (bounds : ∀ i < k, Outcome (Gadget.decode n (rep i))) :
    Conclusion B d := by
  let e := Iso.comap (Fintype.equivFinOfCardEq h).symm B
  obtain ⟨i,hi,⟨j⟩⟩ := coverage _ (fun v => (e.degree_eq v).symm.trans (hb _))
  exact transport hb hp d hn (j.symm.trans e) (bounds _ hi)

theorem allOrders [Nonempty V] (hb : B.IsRegularOfDegree 3) (hc : Fintype.card V ≤ 12)
    (hp : Wire7 B P) (d : V → K) (hn : Cut.Safe B (graph ∘ d) (atPort d P)) :
    Conclusion B d := by
  have even := evenOrder B hb
  obtain ⟨v⟩ := ‹Nonempty V›
  have deg := B.degree_lt_card_verts v
  rw [hb v] at deg
  rcases (show Fintype.card V = 4 ∨ Fintype.card V = 6 ∨ Fintype.card V = 8 ∨
     Fintype.card V = 10 ∨ Fintype.card V = 12 by omega) with h|h|h|h|h
  · exact reduceOrder h hb hp d hn Basis4.cover Tests4.complete
  · exact reduceOrder h hb hp d hn Basis6.cover Tests6.complete
  · exact reduceOrder h hb hp d hn Basis8.cover Tests8.complete
  · exact reduceOrder h hb hp d hn Basis10.cover Tests10.complete
  · exact reduceOrder h hb hp d hn Basis12.cover Tests12.complete
end Garcia.Census
