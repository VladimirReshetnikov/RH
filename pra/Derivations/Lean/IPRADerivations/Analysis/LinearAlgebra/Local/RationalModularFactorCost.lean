import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRestrictionCorrection
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalScaledRestriction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalUnitClearing
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeDivisibility
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMatrixTraceAndProjectors
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.ValuationMul

/-! # Clearing through a factorization modulo a prime power

For a matrix cleared by p^e, factor its numerator modulo p^e through
k coordinates. Dividing the congruence by p^e leaves an integral
correction. This pays only k copies of e, even if the rational matrix
has full rank. For a restriction, the congruence may be checked on the
saturated input span alone. -/

set_option autoImplicit false
set_option maxHeartbeats 2860000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalLocalClearing

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_pw)
open RationalCyclicAction (restricted)
open RationalEntryExpansion (cleared)
open RationalFullRankSolver (full_of_left_inverse)
open RationalLocalLattice (rowBasisSpan rowBasisSpan_integral width_le)
open RationalLocalModuleLength (pPow pInvPow scaleMat_pInvPow_pPow)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat scaleMat_mul_right wellFormedRect_scaleMat)
open RationalMatrixTraceAndProjectors (matSub scaleMat_sub matSub_congr_matEq matSub_sub_cancel)
open RationalMatrixValuation (modAt divide_integral)
open RationalPrimeValuation (nonzero ratio value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p e A B C F m b r k U P V L T : PTm n}

theorem cost_of_mod_factor (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] cleared p e A m r)
    (cong : Γ ⊢[PRAAx] modAt p e (scaleMat (pPow p e) A m r) (matMul B C m k r) m r) :
    Γ ⊢[PRAAx] le (clearCost p A m r) (k * e) := by
  let D := scaleMat (pPow p e) A m r
  let s := pInvPow p e
  let Y := matMul B C m k r
  let H := scaleMat s (matSub D Y m r) m r
  have ih : Γ ⊢[PRAAx] integralRect p H m r := divide_integral hp cong
  have sub : Γ ⊢[PRAAx] matEq H (matSub A (scaleMat s Y m r) m r) m r :=
    matEq_trans (scaleMat_sub s D Y m r)
      (matSub_congr_matEq (scaleMat_pInvPow_pPow p e A m r hp) (matEq_refl _ _ _))
  have factor : Γ ⊢[PRAAx] matEq (matMul (scaleMat s B m k) C m k r) (matSub A H m r) m r :=
    matEq_trans (scaleMat_mul_right s B C m k r)
      (matEq_symm (matEq_trans (matSub_congr_matEq (matEq_refl A m r) sub)
        (matSub_sub_cancel A (scaleMat s Y m r) m r)))
  have hd := pw_one_le (le_trans Common.one_le_two hp.andE₁) e
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) (val_pw e hp.andE₁))
    (cost_of_scaled_correction hp hd hc ih factor)

theorem restriction_of_mod_factor (hp : Γ ⊢[PRAAx] prime p)
    (width : Γ ⊢[PRAAx] le r b) (hc : Γ ⊢[PRAAx] cleared p e A m b)
    (cong : let S := rowBasisSpan p F b r
            Γ ⊢[PRAAx] modAt p e (scaleMat (pPow p e) (matMul A S m b r) m r)
              (matMul B C m k r) m r) :
    Γ ⊢[PRAAx] le (restrictionCost p A F m b r) (k * e) := by
  let S := rowBasisSpan p F b r
  refine cost_of_mod_factor hp ?_ cong
  exact integralRect_congr_matEq _ _ _ m r hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_symm (scaleMat_mul_right _ A S m b r))
    (integralRect_matMul _ _ _ m b r hp hc (rowBasisSpan_integral p F b r hp width))

theorem scaled_order_of_mod_factor (t : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] restricted U P V L T b r)
    (hn : Γ ⊢[PRAAx] nonzero (determinant T r))
    (hc : Γ ⊢[PRAAx] cleared p e (scaleMat (ratio p t.neg t.pos) U b b) b b)
    (cong : let R := scaleMat (ratio p t.neg t.pos) U b b
            let S := rowBasisSpan p V b r
            Γ ⊢[PRAAx] modAt p e (scaleMat (pPow p e) (matMul R S b b r) b r)
              (matMul B C b k r) b r) :
    Γ ⊢[PRAAx] zle (ZT.ofNat r*t) (value p (determinant T r) + ZT.ofNat (k*e)) := by
  have wd := width_le (full_of_left_inverse h.andE₂.andE₁)
  have cost := restriction_of_mod_factor (F := V) hp wd hc cong
  have low := scaled_restriction_floor t hp h hn
  ipra_zle zsl low + sl cost

#print axioms cost_of_mod_factor
#print axioms restriction_of_mod_factor
#print axioms scaled_order_of_mod_factor

end LeanProofs.IPRA.Analysis.RationalLocalClearing
