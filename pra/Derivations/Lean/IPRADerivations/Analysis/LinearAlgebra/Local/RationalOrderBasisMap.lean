import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalEntryCancellation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisTransportIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntertwinerDivision
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRoundedPlace
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalNaturalScaling

/-! # The rational basis map of the enlarged order

The numerator divided by the common denominator intertwines the
two multiplication tables. In these coordinates the rounding error
per entry is bounded by one independently of the denominator. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1900000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalDivision (reciprocal rationalEq_refl)
open RationalEmbeddedLength (entries entries_cancel_unit entries_congr)
open RationalIntegerRounding (rounded_error)
open RationalMatrixAlgebra (matEq matMul matEq_refl matEq_trans matEq_symm matMul_congr_right)
open RationalMatrixScaling (scaleMat scaleMat_comm scaleMat_mul_left scaleMat_mul_right
  scaleMat_congr_matEq)
open RationalMatrixTraceAndProjectors (matSub scaleMat_sub matSub_congr_matEq)
open RationalNaturalScaling (divide_scale)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (regRep)

variable {Γ : List (Fm PTm 1)} {p : OrderProgram}

def OrderProgram.basisMap (p : OrderProgram) :=
  scaleMat (reciprocal (natCode p.denom)) p.basis p.d p.d

theorem OrderProgram.basisMap_scale (p : OrderProgram) :
    Γ ⊢[PRAAx] matEq p.basis (scaleMat (natCode p.denom) p.basisMap p.d p.d) p.d p.d :=
  matEq_symm (matEq_trans (scaleMat_comm _ _ p.basis p.d p.d)
    (divide_scale p.denom p.basis p.d p.d (classDenominator_pos p.d p.D)))

theorem OrderProgram.basisMap_action (X : PTm 1) (op : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D) :
    Γ ⊢[PRAAx] preservesAction p.enlarged p p.basisMap X := by
  have link := matEq_trans (matEq_symm (OrderProgram.basis_change (p := p) X op))
    (scaleMat_mul_right (natCode p.denom) p.basis (regRep p.enlarged.E p.d X) p.d p.d p.d)
  exact divide_action_matrix (classDenominator_pos p.d p.D) link p.basisMap_scale

theorem OrderProgram.roundAt_error (p : OrderProgram) (R Q : PTm 1) :
    Γ ⊢[PRAAx] entries (matSub (scaleMat (natCode Q) (matMul R p.basisMap one p.d p.d) one p.d)
      (p.roundAt Q R) one p.d) one p.d one := by
  have hc := classDenominator_pos (Γ := Γ) p.d p.D
  have row := matEq_trans (Γ := Γ) (matMul_congr_right R one p.d p.d p.basisMap_scale)
    (scaleMat_mul_left (natCode p.denom) R p.basisMap one p.d p.d)
  apply entries_cancel_unit hc
  refine entries_congr ?_ (rounded_error R p.basis p.d Q hc)
  refine matEq_trans (scaleMat_sub _ _ _ _ _) (matSub_congr_matEq ?_ (matEq_refl _ _ _))
  exact matEq_trans (scaleMat_comm _ _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm row))

#print axioms OrderProgram.basisMap_scale
#print axioms OrderProgram.basisMap_action
#print axioms OrderProgram.roundAt_error

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
