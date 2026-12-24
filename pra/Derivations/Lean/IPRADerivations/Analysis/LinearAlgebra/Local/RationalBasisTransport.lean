import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaximalOrderEmbedding
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCongruenceRows

/-! # Transport of a rectangular map between enlarged orders

Write each new basis as G/C in the original coordinates. Clearing
the source denominator and the target inverse gives a single
integral numerator matrix with a positive denominator. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 930000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalDivision (rationalEq_refl)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight adj)
open RationalIntegralBlocks (integerRect integer_mul)
open RationalKernelProduct (scalar_rows)
open RationalMatrixAlgebra (matEq matMul matEq_trans matMul_replace_left)
open RationalMatrixScaling (scaleMat scaleMat_mul_left scaleMat_congr_matEq)
open RationalMatrixValuation (nat_scale_mul)
open RationalSignedInteger (natCode)

variable {Γ : List (Fm PTm 1)} {p q : OrderProgram} {P : PTm 1}

def transportNum (p q : OrderProgram) (P : PTm 1) :=
  scaleMat (natCode q.denom)
    (matMul (adj q.basis q.d) (matMul P p.basis q.d p.d p.d) q.d q.d p.d) q.d p.d

def transportDen (p q : OrderProgram) := weight q.basis q.d * p.denom

theorem transport_integer (op : Γ ⊢[PRAAx] orderData p.E p.e p.d p.D)
    (oq : Γ ⊢[PRAAx] orderData q.E q.e q.d q.D)
    (ip : Γ ⊢[PRAAx] integerRect P q.d p.d) :
    Γ ⊢[PRAAx] integerRect (transportNum p q P) q.d p.d := by
  have a := OrderProgram.basis_data (p := p) op
  have b := OrderProgram.basis_data (p := q) oq
  exact integer_scale q.denom (integer_mul (RationalIntegralAdjugate.integral b.andE₁ b.andE₂.andE₁)
    (integer_mul ip a.andE₁))

theorem transport_positive (p : OrderProgram) (oq : Γ ⊢[PRAAx] orderData q.E q.e q.d q.D) :
    Γ ⊢[PRAAx] le one (transportDen p q) :=
  Common.one_le_mul _ _ (OrderProgram.basis_data (p := q) oq).andE₂.andE₁
    (classDenominator_pos p.d p.D)

theorem transport_basis (p : OrderProgram) (P : PTm 1)
    (oq : Γ ⊢[PRAAx] orderData q.E q.e q.d q.D) :
    Γ ⊢[PRAAx] matEq (matMul q.basis (transportNum p q P) q.d q.d p.d)
      (scaleMat (natCode (q.denom * weight q.basis q.d))
        (matMul P p.basis q.d p.d p.d) q.d p.d) q.d p.d := by
  let Z := matMul P p.basis q.d p.d p.d
  have b := OrderProgram.basis_data (p := q) oq
  have eq := matEq_trans
    (matMul_replace_left Z p.d (RationalIntegralAdjugate.right b.andE₁ b.andE₂.andE₁))
    (scalar_rows (weight q.basis q.d) Z p.d q.d)
  exact ipra_chain matEq_trans [
    scaleMat_mul_left (natCode q.denom) q.basis (matMul (adj q.basis q.d) Z q.d q.d p.d)
      q.d q.d p.d,
    scaleMat_congr_matEq (rationalEq_refl _) eq,
    nat_scale_mul q.denom (weight q.basis q.d) Z q.d p.d]

#print axioms transport_integer
#print axioms transport_positive
#print axioms transport_basis

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
