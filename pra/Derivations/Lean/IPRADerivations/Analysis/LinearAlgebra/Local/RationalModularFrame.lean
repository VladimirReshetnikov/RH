import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSaturatedGain
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalModularFactorCost
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalResponseOrder
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalTwistExpansion

/-! # Prime-power rank loss in a frame operator

Suppose W is integral at p and factors modulo p^e through s columns.
On any invariant k-dimensional subspace of its image, the determinant
of W Wᵀ has order at least 2(k−s)e. Both maps contribute to this bound.
The subspace basis need not be integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalRowIndependence (transpose)
open RationalDivision (subst_reciprocal rationalEq_of_eq)
open RationalEntryExpansion (cleared)
open RationalFullRankSolver (fullColumns)
open RationalLocalDefect (optCarryGain)
open RationalLocalLattice (rowBasisSpan width_le onSaturation return_floor)
open RationalLocalModuleLength (pInvPow scaleMat_pPow_pInvPow)
open RationalLocalOptimalCarry (optCarryCost clearCost_transpose clearCost_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_right subst_scaleMat scaleMat_congr_matEq
  wellFormedRect_scaleMat)
open RationalMatrixTraceAndProjectors (transpose_scaleMat)
open RationalMatrixValuation (modAt pPow_code eqAt transAt)
open RationalPrimeValuation (ratio value nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalTwistFactor (reciprocal_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e W V T B C m b k s : PTm n}

theorem cost_after_division (hp : Γ ⊢[PRAAx] prime p)
    (hw : Γ ⊢[PRAAx] integralRect p W m b)
    (cong : Γ ⊢[PRAAx] modAt p e W (matMul B C m s b) m b) :
    Γ ⊢[PRAAx] le (clearCost p (scaleMat (pInvPow p e) W m b) m b) (s*e) := by
  have eq := scaleMat_pPow_pInvPow p e W m b hp
  refine cost_of_mod_factor hp ?_ (transAt hp (eqAt hp eq) cong)
  unfold cleared
  ipra_rw [← pPow_code p e] using [subst_integralRect,subst_scaleMat]
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _) eq hw

private theorem inverse_power_code (e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] pInvPow p e ≐ ratio p zero e := by
  unfold pInvPow ratio
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) e
  ipra_rw [pPow_code,reciprocal_natCode pos,pw_zero]
    using [subst_reciprocal,RationalIntegerNormalization.subst_normalize,ZT.subst_ofNat]

theorem gain_of_mod_factor (hp : Γ ⊢[PRAAx] prime p)
    (hw : Γ ⊢[PRAAx] integralRect p W m b)
    (cong : Γ ⊢[PRAAx] modAt p e W (matMul B C m s b) m b) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (b*e))
      (optCarryGain p W m b (ZT.ofNat e) + ZT.ofNat (s*e)) := by
  have fee := cost_after_division hp hw cong
  have eq := scaleMat_congr_matEq (rationalEq_of_eq (inverse_power_code e hp)) (matEq_refl W m b)
  have bound : Γ ⊢[PRAAx] le (optCarryCost p W m b (ZT.ofNat e)) (s*e) :=
    le_congr (clearCost_congr_matEq _ _ _ _ _ hp eq) (.eqRefl _) fee
  ipra_zle [optCarryGain] sl bound

theorem cost_on_saturation (e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hv : Γ ⊢[PRAAx] fullColumns V b k) (W m : PTm n) :
    Γ ⊢[PRAAx] le (optCarryCost p (onSaturation p W V m b k) m k (ZT.ofNat e))
      (clearCost p (scaleMat (pInvPow p e) W m b) m b) := by
  have inv := inverse_power_code e hp
  let S := rowBasisSpan p V b k
  let A := scaleMat (pInvPow p e) W m b
  have eq := matEq_trans (scaleMat_mul_right (pInvPow p e) W S m b k)
    (scaleMat_congr_matEq (rationalEq_of_eq inv) (matEq_refl (matMul W S m b k) m k))
  exact le_congr (clearCost_congr_matEq _ _ _ _ _ hp eq) (.eqRefl _)
    (restriction_le_ambient A V m hp (width_le hv))

theorem frame_order_of_cost {c : PTm n} (e : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hv : Γ ⊢[PRAAx] fullColumns V m k)
    (act : Γ ⊢[PRAAx] matEq (matMul V T m k k)
      (matMul W (matMul (transpose W m b) V b m k) m b k) m k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T k))
    (paid : Γ ⊢[PRAAx] le (clearCost p (scaleMat (pInvPow p e) W m b) m b) c) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (two*k*e))
      (value p (determinant T k) + ZT.ofNat (two*c)) := by
  let R := transpose W m b
  let F := matMul R V b m k
  let a := ZT.ofNat e
  let u := pInvPow p e
  have hf := response_full hv act nz
  have back := clearCost_congr_matEq _ _ _ _ _ hp (transpose_scaleMat u W m b)
  have eq := back.eqSymm.eqTrans (clearCost_transpose p (scaleMat u W m b) m b hp)
  have l := le_trans (cost_on_saturation e hp hf W m) paid
  have r := le_trans (cost_on_saturation e hp hv R b)
    (le_congr eq.eqSymm (.eqRefl _) paid)
  have h := return_floor a a hp hv act nz
  ipra_zle [optCarryGain,a,F,R] zsl h + sl l + sl r

theorem frame_order (hp : Γ ⊢[PRAAx] prime p) (hv : Γ ⊢[PRAAx] fullColumns V m k)
    (act : Γ ⊢[PRAAx] matEq (matMul V T m k k)
      (matMul W (matMul (transpose W m b) V b m k) m b k) m k)
    (nz : Γ ⊢[PRAAx] nonzero (determinant T k))
    (hw : Γ ⊢[PRAAx] integralRect p W m b)
    (cong : Γ ⊢[PRAAx] modAt p e W (matMul B C m s b) m b) :
    Γ ⊢[PRAAx] zle (ZT.ofNat (two*k*e))
      (value p (determinant T k) + ZT.ofNat (two*s*e)) := by
  have low := frame_order_of_cost e hp hv act nz (cost_after_division hp hw cong)
  ipra_zle zsl low

#print axioms cost_after_division
#print axioms gain_of_mod_factor
#print axioms cost_on_saturation
#print axioms frame_order_of_cost
#print axioms frame_order

end LeanProofs.IPRA.Analysis.RationalLocalClearing
