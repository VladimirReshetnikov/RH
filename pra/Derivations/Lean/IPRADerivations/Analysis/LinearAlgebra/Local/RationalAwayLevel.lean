import IPRADerivations.Analysis.LinearAlgebra.Local.RationalReadArrows
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalTwistExpansion
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.TeichmullerCharacter

/-! # Prime-power markings away from the denominator

If X = D Z with integer Z, dividing X by p^a preserves every
q-power factor of D at primes q not dividing p. Consequently
both changes of basis I ± X/p^a are integral and reduce to I there. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.RationalSlicedFrame

open_ipra


open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (pw_pos')
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (prime_not_dvd_power)
open RationalBlockTriangular (integralRect_matAdd)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_normalize)
open RationalDivision (subst_reciprocal rationalEq_refl)
open RationalIndependentColumns (complement)
open RationalIntegralBlocks (integerRect integral_of_integer)
open RationalLocalEigenvalueCount (integral_scalarOfNat)
open RationalLocalModuleLength (pInvPow)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_comm
  integralRect_scaleMat wellFormedRect_scaleMat)
open RationalMatrixTraceAndProjectors (integralRect_matSub)
open RationalMatrixValuation
open RationalRadicalConjugacy (shear)
open RationalSignedInteger (natCode)
open RationalTwistFactor (reciprocal_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q a s D X Z m r : PTm n}

theorem integral_inverse_away (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] prime q) (nd : Γ ⊢[PRAAx] neg (dvd q p)) :
    Γ ⊢[PRAAx] integral q (pInvPow p a) := by
  have pos := Common.one_le_of_pos (pw_pos' (Common.pos_of_two_le hp.andE₁) a)
  unfold pInvPow
  ipra_rw [pPow_code,reciprocal_natCode pos] using [subst_integral,subst_reciprocal]
  exact integral_normalize _ _ _ hq pos (prime_not_dvd_power _ _ _ hq nd)

theorem level_bound (hq : Γ ⊢[PRAAx] prime q) (hd : Γ ⊢[PRAAx] dvd (pw q s) D)
    (iz : Γ ⊢[PRAAx] integralRect q Z m r) :
    Γ ⊢[PRAAx] bound q (scaleMat (natCode D) Z m r) m r (ZT.ofNat s) := by
  have v := scaled_bound s hq (integralRect_scaleMat _ _ _ _ _ hq
    (integral_scalarOfNat q (quo D (pw q s)) hq) iz)
  ipra_rw [pPow_code] at v using [subst_bound,subst_scaleMat]
  exact of_equal hq (matEq_trans (nat_scale_congr _ _ _ (factor_of_dvd hd))
    (matEq_symm (nat_scale_mul _ _ _ _ _))) v

theorem undoPower_away (a : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] prime q) (nd : Γ ⊢[PRAAx] neg (dvd q p))
    (hd : Γ ⊢[PRAAx] dvd (pw q s) D) (iz : Γ ⊢[PRAAx] integerRect Z m m)
    (e : Γ ⊢[PRAAx] matEq X (scaleMat (natCode D) Z m m) m m) :
    Γ ⊢[PRAAx] bound q (undoPower p a X m) m m (ZT.ofNat s) := by
  have u := integralRect_scaleMat _ _ _ _ _ hq (integral_inverse_away a hp hq nd)
    (integral_of_integer hq iz)
  exact of_equal hq (matEq_trans (scaleMat_congr_matEq (rationalEq_refl _) e)
    (scaleMat_comm _ _ _ _ _)) (level_bound hq hd u)

theorem shear_marking (hq : Γ ⊢[PRAAx] prime q)
    (wf : Γ ⊢[PRAAx] wellFormedRect X m m)
    (v : Γ ⊢[PRAAx] bound q X m m (ZT.ofNat s)) :
    Γ ⊢[PRAAx] integralRect q (complement X m) m m ⋏ integralRect q (shear X m) m m ⋏
      modAt q s (complement X m) (identityMat m) m m ⋏
      modAt q s (shear X m) (identityMat m) m m := by
  have i := integral_of_bound hq wf (bound_mono (ZT.ofNat_le (zero_le s)) v)
  have u := integralRect_identityMat q m hq
  refine ipra_and [integralRect_matSub hq u i,integralRect_matAdd _ _ _ _ _ hq u i,
    symmAt hq (of_equal hq ?_ v),of_equal hq ?_ v]
  · unfold complement
    ipra_mat_expr
  · unfold shear
    ipra_mat_expr

#print axioms integral_inverse_away
#print axioms level_bound
#print axioms undoPower_away
#print axioms shear_marking

end LeanProofs.IPRA.Analysis.RationalSlicedFrame
