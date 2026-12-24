import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalOrderEmbedding

/-! # Absolute norm in the enlarged basis

Taking determinants of the change of basis identity cancels the
basis index and leaves the denominator raised to the order rank. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (weight_mul)
open RationalDeterminantTransfer (weight_product)
open RationalIntegralBlocks (integerRect integer_mul integer_regular)
open RationalMatrixAlgebra (matMul matEq_trans matEq_symm)
open RationalMatrixScaling (scaleMat_mul_right)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (regRep)

variable {Γ : List (Fm PTm 1)} {p : OrderProgram}

theorem OrderProgram.basis_norm (X : PTm 1)
    (op : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (ix : Γ ⊢[PRAAx] integerRect X p.d one) :
    Γ ⊢[PRAAx] norm p.E p.d (matMul p.basis X p.d p.d one) ≐
      pw p.denom p.d * norm p.enlarged.E p.d X := by
  have b := OrderProgram.basis_data (p := p) op
  have t := integer_regular (OrderProgram.enlarged_data (p := p) op).andE₂.andE₁ ix
  have s := integer_regular op.andE₂.andE₁ (integer_mul b.andE₁ ix)
  have eq := matEq_trans (matEq_symm (OrderProgram.basis_change (p := p) X op))
    (scaleMat_mul_right (natCode p.denom) p.basis (regRep p.enlarged.E p.d X) p.d p.d p.d)
  have det := weight_product s (integer_mul b.andE₁ t) b.andE₁ eq
  unfold norm
  apply Common.mul_cancel_eq (Common.pos_of_one_le b.andE₂.andE₁)
  refine (mul_comm _ _).eqTrans (det.eqTrans ?_)
  refine (congrMul (.eqRefl _) (weight_mul b.andE₁ t).eqSymm).eqTrans ?_
  ipra_ring

#print axioms OrderProgram.basis_norm

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
