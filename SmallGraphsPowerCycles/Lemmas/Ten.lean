module
public import SmallGraphsPowerCycles.Lemmas.Free10
public section
namespace Garcia.Terminal
open SimpleGraph SmallGraphsPowerCycles
open scoped Classical

/-- Two vertices of degree two, with all other degrees three. -/
theorem ten {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 10) (T : Finset V) (ht : T.card = 2)
    (hd : ∀ v, G.degree v = if v ∈ T then 2 else 3) :
    hasCycle G 4 ∨ hasCycle G 8 :=
  transfer Garcia.Free10.forced G hn T ht hd
end Garcia.Terminal
