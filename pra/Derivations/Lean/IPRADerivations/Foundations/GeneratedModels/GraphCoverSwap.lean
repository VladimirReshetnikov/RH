import IPRADerivations.Foundations.GeneratedModels.GraphCover

/-! # Covering a graph with its coordinates reversed

Swapping the two labels preserves the number of represented pairs,
even when the table has repeated rows. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Foundations.BoundedClasses

open_ipra
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open MaximalContexts (Uses)

variable {D : PRAModel} {x : D.V} {N M z w y r : PTm 1} {F G V : PTm 2}

theorem hasPair.swap (h : hasPair D x F G N z r y) : hasPair D x G F N z y r := by
  obtain ⟨j,hj,l,s⟩ := h
  exact ⟨j,hj,s,l⟩

private theorem swap_le (F G : PTm 2) (N z : PTm 1) :
    le (size (joint F G) N z) (size (joint G F) N z) ∈ theory D x := by
  refine size_le_of_cover (joint F G) z
    (of_derivation Uses.nil (joint_laws F G N z))
    (of_derivation Uses.nil (joint_laws G F N z)) ?_ ?_
  · intro i hi
    refine ⟨i,hi,?_⟩
    ipra_derive []
    exact joint_of_eq (.eqRefl _) (.eqRefl _)
  · intro i j u v _ _ _ _ ui vj uv
    ipra_derive [ui,vj,uv]
    have a := joint_eq ui
    have b := joint_eq vj
    have c := joint_eq uv
    exact joint_of_eq (a.andE₁.eqSymm.eqTrans (c.andE₂.eqTrans b.andE₁))
      (a.andE₂.eqSymm.eqTrans (c.andE₁.eqTrans b.andE₂))

theorem joint_size_swap (F G : PTm 2) (N z : PTm 1) :
    (size (joint F G) N z ≐ size (joint G F) N z) ∈ theory D x := by
  ipra_derive [a := swap_le (D := D) (x := x) F G N z,b := swap_le (D := D) (x := x) G F N z]
  exact le_antisymm a b

theorem graphCovered_of_swap (cap : le (size (joint F G) N z) M ∈ theory D x)
    (rows : ∀ i, lt i M ∈ theory D x → hasPair D x F G N z i (inst2 V i w))
    (last : hasPair D x F G N z r y) : graphCovered D x V M w y r := by
  refine ⟨G,F,N,z,?_,fun i hi => (rows i hi).swap,last.swap⟩
  ipra_derive [cap,eq := joint_size_swap (D := D) (x := x) F G N z]
  exact le_congr eq (.eqRefl _) cap

#print axioms hasPair.swap
#print axioms joint_size_swap
#print axioms graphCovered_of_swap

end LeanProofs.IPRA.Foundations.BoundedClasses
