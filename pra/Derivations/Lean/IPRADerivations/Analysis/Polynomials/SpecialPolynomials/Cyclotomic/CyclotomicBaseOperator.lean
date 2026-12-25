import IPRADerivations.Analysis.Polynomials.SpecialPolynomials.Cyclotomic.CyclotomicRadicalShift

/-! # The one-block table in the cyclotomic power basis

There is no wrap and the only block inclusion acts as the identity.
The i-th basis matrix therefore acts by multiplication by X^i. -/

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.Analysis

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open RationalBlockCarry (factor_zero subst_factor)
open RationalBlockShift (step step_at subst_shifts)
open RationalFirstBlock (block subst_block block_standard)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (subst_stdCol)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P i : PTm n}

theorem RationalFirstBlock.single_block (h : PTm n) :
    Γ ⊢[PRAAx] matEq (block one h zero) (identityMat h) h h := by
  apply matEq_of_action
  unfold sameAction
  ipra_enter [hi] using [subst_matEq,subst_matMul,subst_stdCol,subst_block,subst_identityMat]
  ipra_scope i sh Δ
  have col := block_standard (s := zero) (le_refl one) (one_mul (sh h)).eqSymm hi
  have e : Δ ⊢[PRAAx] zero * sh h + i ≐ i := by ipra_ring
  ipra_rw [e] at col using [subst_matEq,subst_stdCol]
  exact matEq_trans col (matEq_symm (matMul_id_left _ _ _))

namespace CyclotomicPowerColumn

theorem base_operator (hP : Γ ⊢[PRAAx] le one P) (hi : Γ ⊢[PRAAx] lt i (phi P)) :
    Γ ⊢[PRAAx] matEq (entry (multiplication one P zero (phi P)) i)
      (op P (basis (phi P) i)) (phi P) (phi P) := by
  have law := basis_shift zero hP (one_mul (phi P)).eqSymm hi
  have qr := Order.no_carry hi
  ipra_rw [qr.andE₁,qr.andE₂] at law using [subst_shifts,subst_op,subst_basis]
  have act := step_at law (u := zero) (le_refl one)
  unfold step at act
  have low := Order.no_carry (lt_congr (zero_add zero).eqSymm (.eqRefl one) (le_refl (Γ := Γ) one))
  ipra_rw [low.andE₁,low.andE₂.eqTrans (zero_add zero)] at act using
    [subst_matEq,subst_matMul,subst_block,subst_factor]
  have inc := RationalFirstBlock.single_block (Γ := Γ) (phi P)
  refine matEq_trans (matEq_symm (matMul_id_right _ _ _))
    (matEq_trans (matMul_congr_right _ _ _ _ (matEq_symm inc)) (matEq_trans act ?_))
  exact matEq_trans (matEq_matMul inc (factor_zero _ _ _)) (matMul_id_left _ _ _)

#print axioms RationalFirstBlock.single_block
#print axioms base_operator

end CyclotomicPowerColumn
end LeanProofs.IPRA.Analysis
