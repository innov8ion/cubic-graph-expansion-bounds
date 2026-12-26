module
public import SmallGraphsPowerCycles.Lemmas.FourteenSquare
public import SmallGraphsPowerCycles.Lemmas.Optimal
@[expose] public section
namespace Garcia.SquareMinimum
open SimpleGraph SimpleGraph.Walk SmallGraphsPowerCycles Library Census
open scoped Classical

theorem attained : possible 14 := by
  obtain ⟨hc,hb,⟨q,hq,hl,_⟩,hw,_,_,_,hs⟩ := FourteenSquare.witness
  exact ⟨FourteenSquare.V,inferInstance,FourteenSquare.B,FourteenSquare.d,FourteenSquare.P,
    hc,hb,⟨_,q,hq,hl⟩,hw,hs⟩

/-- A finite cubic base containing a square has at least 14 vertices if some §6 expansion
avoids 4-, 8- and 16-cycles. The hypothesis places no limit on the expanded order. -/
theorem lowerBound {V : Type} [Fintype V] (B : SimpleGraph V)
    (d : V → K) (P : V → V → Fin 7) (hb : B.IsRegularOfDegree 3)
    (sq : hasCycle B 4) (hp : Wire7 B P) (hs : safe (expand B d P)) :
    14 ≤ Fintype.card V := by
  have : Nonempty V := ⟨sq.choose⟩
  have he := evenOrder B hb
  have hn : ¬ Fintype.card V ≤ 12 := fun hc => noSquare B d P hc hb hp hs sq
  omega

theorem exactMinimum : IsLeast {n | possible n} 14 := by
  refine ⟨attained,?_⟩
  rintro _ ⟨V,fv,B,d,P,rfl,hb,sq,hp,hs⟩
  exact lowerBound B d P hb sq hp hs
end Garcia.SquareMinimum
