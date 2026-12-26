module
public import SmallGraphsPowerCycles.Lemmas.Free11
public section
namespace Garcia.Terminal
open SimpleGraph SmallGraphsPowerCycles
open scoped Classical

/-- Three vertices of degree two, with all other degrees three. -/
theorem eleven {V : Type} [Fintype V] (G : SimpleGraph V)
    (hn : Fintype.card V = 11) (T : Finset V) (ht : T.card = 3)
    (hd : ∀ v, G.degree v = if v ∈ T then 2 else 3) :
    hasCycle G 4 ∨ hasCycle G 8 :=
  transfer Garcia.Free11.forced G hn T ht hd
end Garcia.Terminal
