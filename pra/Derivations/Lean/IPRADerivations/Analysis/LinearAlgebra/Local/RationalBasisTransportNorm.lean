import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalBasisTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormScaling

/-! # Norm transfer across enlarged bases

A transported image determines an equality in the original coordinates
after clearing the two denominators. The rank relation then identifies
the powers of the source denominator in the two absolute norms. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalDivision (rationalEq_refl)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalLevelBasis (cancel_scale)
open RationalMatrixAlgebra (matEq matMul matEq_refl matEq_trans matEq_symm matMul_congr_right
  matMul_replace_left matMul_assoc)
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixValuation (nat_scale_mul nat_scale_congr)
open RationalSignedInteger (natCode)

variable {Γ : List (Fm PTm 1)} {p q : OrderProgram} {P X Y n : PTm 1}

theorem transport_coordinates (oq : Γ ⊢[PRAAx] orderData q.E q.e q.d q.D)
    (eq : Γ ⊢[PRAAx] matEq (matMul (transportNum p q P) X q.d p.d one)
      (scaleMat (natCode (transportDen p q)) Y q.d one) q.d one) :
    Γ ⊢[PRAAx] matEq (scaleMat (natCode p.denom) (matMul q.basis Y q.d q.d one) q.d one)
      (scaleMat (natCode q.denom) (matMul P (matMul p.basis X p.d p.d one) q.d p.d one) q.d one)
      q.d one := by
  let w := weight q.basis q.d
  let Z := matMul P (matMul p.basis X p.d p.d one) q.d p.d one
  apply cancel_scale (OrderProgram.basis_data (p := q) oq).andE₂.andE₁
  exact ipra_chain matEq_trans [
    nat_scale_mul w p.denom (matMul q.basis Y q.d q.d one) q.d one,
    matEq_symm (scaleMat_mul_left (natCode (transportDen p q)) q.basis Y q.d q.d one),
    matMul_congr_right q.basis q.d q.d one (matEq_symm eq),
    matMul_replace_left X one (transport_basis (q := q) p P oq),
    scaleMat_mul_right (natCode (q.denom * w)) (matMul P p.basis q.d p.d p.d) X q.d p.d one,
    scaleMat_congr_matEq (rationalEq_refl _) (matMul_assoc P p.basis X q.d p.d p.d one),
    nat_scale_congr Z q.d one (mul_comm q.denom w),
    matEq_symm (nat_scale_mul w q.denom Z q.d one)]

theorem transport_image_norm (op : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (oq : Γ ⊢[PRAAx] orderData q.E q.e q.d q.D)
    (ip : Γ ⊢[PRAAx] integerRect P q.d p.d)
    (ix : Γ ⊢[PRAAx] integerRect X p.d one)
    (iy : Γ ⊢[PRAAx] integerRect Y q.d one)
    (eq : Γ ⊢[PRAAx] matEq (matMul (transportNum p q P) X q.d p.d one)
      (scaleMat (natCode (transportDen p q)) Y q.d one) q.d one) :
    Γ ⊢[PRAAx] norm q.E q.d (matMul P (matMul p.basis X p.d p.d one) q.d p.d one) ≐
      pw p.denom q.d * norm q.enlarged.E q.d Y := by
  have g := (OrderProgram.basis_data (p := p) op).andE₁
  have f := (OrderProgram.basis_data (p := q) oq).andE₁
  have cross := transport_coordinates (p := p) (q := q) oq eq
  have lhs := norm_scale oq.andE₂.andE₁ (integer_mul ip (integer_mul g ix)) cross
  have rhs := norm_scale oq.andE₂.andE₁ (integer_mul f iy)
    (matEq_refl (scaleMat (natCode p.denom) (matMul q.basis Y q.d q.d one) q.d one) q.d one)
  have pos : Γ ⊢[PRAAx] le one q.denom := classDenominator_pos q.d q.D
  apply Common.mul_cancel_eq (Common.pos_of_one_le (pw_one_le pos q.d))
  refine lhs.eqSymm.eqTrans (rhs.eqTrans ?_)
  refine (congrMul (.eqRefl _) (OrderProgram.basis_norm (p := q) Y oq iy)).eqTrans ?_
  ipra_ring

theorem transport_norm (op : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (oq : Γ ⊢[PRAAx] orderData q.E q.e q.d q.D)
    (ip : Γ ⊢[PRAAx] integerRect P q.d p.d)
    (ix : Γ ⊢[PRAAx] integerRect X p.d one)
    (iy : Γ ⊢[PRAAx] integerRect Y q.d one)
    (dim : Γ ⊢[PRAAx] p.d ≐ n * q.d)
    (old : Γ ⊢[PRAAx] norm p.E p.d (matMul p.basis X p.d p.d one) ≐
      pw (norm q.E q.d (matMul P (matMul p.basis X p.d p.d one) q.d p.d one)) n)
    (eq : Γ ⊢[PRAAx] matEq (matMul (transportNum p q P) X q.d p.d one)
      (scaleMat (natCode (transportDen p q)) Y q.d one) q.d one) :
    Γ ⊢[PRAAx] norm p.enlarged.E p.d X ≐ pw (norm q.enlarged.E q.d Y) n := by
  have h := transport_image_norm (p := p) (q := q) op oq ip ix iy eq
  have exp := (pw_pow (Γ := Γ) p.denom q.d n).eqTrans
    (congrAp2 powF ((mul_comm q.d n).eqTrans dim.eqSymm) (.eqRefl p.denom))
  have pos : Γ ⊢[PRAAx] le one p.denom := classDenominator_pos p.d p.D
  apply Common.mul_cancel_eq (Common.pos_of_one_le (pw_one_le pos p.d))
  exact ipra_chain [← OrderProgram.basis_norm (p := p) X op ix, old,
    congrAp2 powF (.eqRefl n) h, pw_mul_bases (pw p.denom q.d) (norm q.enlarged.E q.d Y) n,
    congrMul exp (.eqRefl _)]

#print axioms transport_coordinates
#print axioms transport_image_norm
#print axioms transport_norm

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
