import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisTransportNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates

/-! # Retraction of transported columns

It suffices that the original composite fixes the particular column
in the original basis. No integrality of the columns is required. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalDivision (rationalEq_refl)
open RationalKernelProduct (cancel_left)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra (matEq matMul matEq_trans matEq_symm matMul_congr_left matMul_congr_right)
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalSignedInteger (natCode)

variable {Γ : List (Fm PTm 1)} {p q : OrderProgram} {P I X Y V : PTm 1}

theorem transport_retraction (op : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (oq : Γ ⊢[PRAAx] orderData q.E q.e q.d q.D)
    (forward : Γ ⊢[PRAAx] matEq (matMul (transportNum p q P) X q.d p.d one)
      (scaleMat (natCode (transportDen p q)) Y q.d one) q.d one)
    (back : Γ ⊢[PRAAx] matEq (transportNum q p I)
      (scaleMat (natCode (transportDen q p)) V p.d q.d) p.d q.d)
    (fix : Γ ⊢[PRAAx] matEq
      (matMul I (matMul P (matMul p.basis X p.d p.d one) q.d p.d one) p.d q.d one)
      (matMul p.basis X p.d p.d one) p.d one) :
    Γ ⊢[PRAAx] matEq (matMul V Y p.d q.d one) X p.d one := by
  have f := transport_coordinates (p := p) (q := q) oq forward
  have g := transport_coordinates (p := q) (q := p) op
    (matEq_trans (matMul_congr_left Y p.d q.d one back)
      (scaleMat_mul_right (natCode (transportDen q p)) V Y p.d q.d one))
  apply cancel_left (OrderProgram.basis_data (p := p) op).andE₂.andE₁
  apply cancel_scale (classDenominator_pos q.d q.D)
  exact ipra_chain matEq_trans [g,
    matEq_symm (scaleMat_mul_left (natCode p.denom) I (matMul q.basis Y q.d q.d one) p.d q.d one),
    matMul_congr_right I p.d q.d one f,
    scaleMat_mul_left (natCode q.denom) I
      (matMul P (matMul p.basis X p.d p.d one) q.d p.d one) p.d q.d one,
    scaleMat_congr_matEq (rationalEq_refl _) fix]

#print axioms transport_retraction

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
