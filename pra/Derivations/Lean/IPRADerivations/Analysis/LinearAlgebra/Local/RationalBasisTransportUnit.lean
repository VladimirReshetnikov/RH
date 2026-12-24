import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticeChainScale

/-! # Transport on columns with known old and new coordinates

An exact image in the original coordinates gives the corresponding
scaled image in the enlarged orders. In particular a unital map
carries the new unit to the other new unit times the denominator. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 930000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (cancel_chain_scale)
open RationalDivision (rationalEq_refl)
open RationalIntegralAdjugate (weight)
open RationalMatrixAlgebra (matEq matMul matEq_trans matEq_symm matMul_replace_left matMul_replace_right)
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixValuation (nat_scale_mul nat_scale_congr)
open RationalSignedInteger (natCode)

variable {Γ : List (Fm PTm 1)} {p q : OrderProgram} {P X Y U V : PTm 1}

theorem transport_image (oq : Γ ⊢[PRAAx] orderData q.E q.e q.d q.D)
    (src : Γ ⊢[PRAAx] matEq (matMul p.basis U p.d p.d one)
      (scaleMat (natCode p.denom) X p.d one) p.d one)
    (dst : Γ ⊢[PRAAx] matEq (matMul q.basis V q.d q.d one)
      (scaleMat (natCode q.denom) Y q.d one) q.d one)
    (eq : Γ ⊢[PRAAx] matEq (matMul P X q.d p.d one) Y q.d one) :
    Γ ⊢[PRAAx] matEq (matMul (transportNum p q P) U q.d p.d one)
      (scaleMat (natCode (transportDen p q)) V q.d one) q.d one := by
  let c := q.denom * weight q.basis q.d
  have lift := ipra_chain matEq_trans [
    matMul_replace_right P q.d src,
    scaleMat_mul_left (natCode p.denom) P X q.d p.d one,
    scaleMat_congr_matEq (rationalEq_refl _) eq]
  have factors : Γ ⊢[PRAAx] c * p.denom ≐ transportDen p q * q.denom :=
    (mul_assoc q.denom (weight q.basis q.d) p.denom).eqTrans (mul_comm _ _)
  apply cancel_chain_scale (OrderProgram.basis_data (p := q) oq).andE₂.andE₁
  exact ipra_chain matEq_trans [
    matMul_replace_left U one (transport_basis (q := q) p P oq),
    scaleMat_mul_right (natCode c) (matMul P p.basis q.d p.d p.d) U q.d p.d one,
    scaleMat_congr_matEq (rationalEq_refl _) lift,
    nat_scale_mul c p.denom Y q.d one,
    nat_scale_congr Y q.d one factors,
    matEq_symm (nat_scale_mul (transportDen p q) q.denom Y q.d one),
    scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm dst)]

theorem transport_unit (op : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (oq : Γ ⊢[PRAAx] orderData q.E q.e q.d q.D)
    (unit : Γ ⊢[PRAAx] matEq (matMul P p.e q.d p.d one) q.e q.d one) :
    Γ ⊢[PRAAx] matEq (matMul (transportNum p q P) p.enlarged.e q.d p.d one)
      (scaleMat (natCode (transportDen p q)) q.enlarged.e q.d one) q.d one :=
  transport_image (p := p) (q := q) oq (OrderProgram.basis_data (p := p) op).andE₂.andE₂
    (OrderProgram.basis_data (p := q) oq).andE₂.andE₂ unit

#print axioms transport_image
#print axioms transport_unit

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
