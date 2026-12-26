module
public import SmallGraphsPowerCycles.Lemmas.Expansion
public section
namespace Garcia.Census
open SimpleGraph SmallGraphsPowerCycles Library
open scoped Classical

private def insideAt (k : K) (a : Fin 7) :=
  Finset.univ.filter fun b => a ≠ b ∧ ((a,b) ∈ Library.edges k ∨ (b,a) ∈ Library.edges k)
private def outsideAt (k : K) (a : Fin 7) :=
  ({0,1,2} : Finset (Fin 7)).filter fun b => a = socket k b
private theorem localDegree : ∀ k : K, ∀ a : Fin 7, a.val < size k →
    (insideAt k a).card + (outsideAt k a).card = 3 := by decide +kernel

variable {V : Type} [Fintype V] (B : SimpleGraph V) (d : V → K) (P : V → V → Fin 7)
theorem cubic (hp : Wire7 B P) : (expand B d P).IsRegularOfDegree 3 := by
  intro v
  let G := padded B d P
  have eq : (expand B d P).degree v = G.degree v.val := by
    rw [← card_neighborSet_eq_degree,← card_neighborSet_eq_degree]
    let i : (expand B d P).neighborSet v → G.neighborSet v.val :=
      fun z => ⟨z.val.val,z.property⟩
    let j : G.neighborSet v.val → (expand B d P).neighborSet v :=
      fun z => ⟨⟨z.val,retained B d P hp ((mem_support _).mpr
        ⟨v.val,(show G.Adj v.val z.val from z.property).symm⟩)⟩,z.property⟩
    exact Fintype.card_congr ⟨i,j,fun _ => rfl,fun _ => rfl⟩
  rw [eq]
  rcases v with ⟨⟨x,a⟩,h⟩
  let i : Fin 7 ↪ V × Fin 7 := ⟨fun b => (x,b),fun _ _ e => congrArg Prod.snd e⟩
  let j : V ↪ V × Fin 7 := ⟨fun y => (y,atPort d P y x),fun _ _ e => congrArg Prod.fst e⟩
  let S := (insideAt (d x) a).map i
  let A := (B.neighborFinset x).filter fun y => a = atPort d P x y
  let T := A.map j
  have hs (y : V) (b : Fin 7) : (y,b) ∈ S ↔ x = y ∧ (graph (d x)).Adj a b := by
    rw [Finset.mem_map]
    change (∃ z ∈ insideAt (d x) a, (x,z) = (y,b)) ↔ _
    simp [insideAt,graph,SimpleGraph.fromRel_adj,and_comm]
  have ht (y : V) (b : Fin 7) : (y,b) ∈ T ↔
      B.Adj x y ∧ a = atPort d P x y ∧ b = atPort d P y x := by
    rw [Finset.mem_map]
    change (∃ z ∈ A, (z,atPort d P z x) = (y,b)) ↔ _
    constructor
    · rintro ⟨z,hz,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨m,w⟩ := Finset.mem_filter.mp hz
      exact ⟨(mem_neighborFinset ..).mp m,w,rfl⟩
    · rintro ⟨m,w,rfl⟩
      exact ⟨y,Finset.mem_filter.mpr ⟨(mem_neighborFinset ..).mpr m,w⟩,rfl⟩
  have dis : Disjoint S T := by
    apply Finset.disjoint_left.mpr
    rintro ⟨y,b⟩ u w
    exact ((ht y b).mp w).1.ne ((hs y b).mp u).1
  have e : G.neighborFinset (x,a) = S ∪ T := by
    ext ⟨y,b⟩
    rw [mem_neighborFinset,Finset.mem_union,hs,ht]; rfl
  have count : A.card = (outsideAt (d x) a).card := by
    apply Finset.card_bij (fun y _ => P x y)
    · intro y hy
      obtain ⟨m,n⟩ := Finset.mem_filter.mp hy
      have hm := (hp x).mapsTo ((mem_neighborFinset ..).mp m)
      refine Finset.mem_filter.mpr ⟨?_,n⟩
      simpa using hm
    · intro y hy z hz
      exact (hp x).injOn ((mem_neighborFinset ..).mp (Finset.mem_filter.mp hy).1)
        ((mem_neighborFinset ..).mp (Finset.mem_filter.mp hz).1)
    · intro b hb
      obtain ⟨m,n⟩ := Finset.mem_filter.mp hb
      obtain ⟨y,hy,rfl⟩ := (hp x).surjOn (show b ∈ ({0,1,2} : Set (Fin 7)) by simpa using m)
      exact ⟨y,Finset.mem_filter.mpr ⟨(mem_neighborFinset ..).mpr hy,n⟩,rfl⟩
  change G.degree (x,a) = 3
  rw [← card_neighborFinset_eq_degree,e,Finset.card_union_of_disjoint dis]
  simp only [S,T,Finset.card_map,count]
  exact localDegree (d x) a h
end Garcia.Census
