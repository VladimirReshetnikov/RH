import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRowPosition

/-! # Assigning consecutive row pairs to the head or the scaled tail -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff of_derivation)
open RationalBlockMatrices (subMat subst_subMat)
open RationalMatrixAlgebra (matEq subst_matEq)

variable {M : PRAModel} {x : M.V} {G d b r U V : PTm 1}

private theorem pair_tail (s : PTm 1) {ε : PTm 1}
    (hb : lt b r ∈ theory M x) (pos : (b ≐ succ (pred b)) ∈ theory M x)
    (hε : lt ε two ∈ theory M x)
    (row : matEq (subMat G (b*two+ε) zero one d) U one d ∈ theory M x) :
    ∃ u, RowPosition M x G d two (two * pred r) s U s u ∧ (u ≐ b*two+ε) ∈ theory M x := by
  have index : (two + (pred b*two+ε) ≐ b*two+ε) ∈ theory M x := by
    ipra_derive [pos]
    have step := (congrMul pos (.eqRefl two)).eqTrans (succ_mul _ _)
    exact (add_assoc two (pred b*two) ε).eqSymm.eqTrans
      (congrAdd ((add_comm two _).eqTrans step.eqSymm) (.eqRefl ε))
  refine ⟨two + (pred b*two+ε),.tail (j := pred b*two+ε) ?_ ?_,index⟩
  · ipra_derive [hb,pos,hε]
    have hr := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hb)
    have small := Common.le_of_lt_succ (lt_congr (.eqRefl _) hr hb)
    exact lt_congr (.eqRefl _) (mul_comm _ _)
      (Order.mul_add_lt_mul (lt_of_lt_of_le (Common.pred_lt pos) small) hε)
  · ipra_derive [index,row]
    ipra_rw [index] using [subst_matEq,subst_subMat]
    exact row

/-- The two rows have the same weight. Only pair zero can lie in the head. -/
theorem RowPosition.pair (s : PTm 1) (hb : lt b r ∈ theory M x)
    (hu : matEq (subMat G (b*two+zero) zero one d) U one d ∈ theory M x)
    (hv : matEq (subMat G (b*two+one) zero one d) V one d ∈ theory M x) :
    ∃ w u v, RowPosition M x G d two (two * pred r) s U w u ∧
      RowPosition M x G d two (two * pred r) s V w v ∧
      (u ≐ b*two+zero) ∈ theory M x ∧ (v ≐ b*two+one) ∈ theory M x ∧
      ((b ≐ zero) ∈ theory M x ∨ w = s) := by
  have h0 : lt zero two ∈ theory M x := by ipra_derive []; exact Common.one_le_two
  have h1 : lt one two ∈ theory M x := by ipra_derive []; exact le_refl two
  rcases mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (zero_or_succ b)) with z | pos
  · have head (ε : PTm 1) (hε : lt ε two ∈ theory M x) : lt (b*two+ε) two ∈ theory M x := by
      ipra_derive [z,hε]
      ipra_rw [z,zero_mul two,zero_add ε]
      exact hε
    exact ⟨one,_,_,.head (head zero h0) hu,.head (head one h1) hv,
      of_derivation .nil (.eqRefl _),of_derivation .nil (.eqRefl _),Or.inl z⟩
  · obtain ⟨u,a,eu⟩ := pair_tail s hb pos h0 hu
    obtain ⟨v,c,ev⟩ := pair_tail s hb pos h1 hv
    exact ⟨s,u,v,a,c,eu,ev,Or.inr rfl⟩

#print axioms pair_tail
#print axioms RowPosition.pair

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
