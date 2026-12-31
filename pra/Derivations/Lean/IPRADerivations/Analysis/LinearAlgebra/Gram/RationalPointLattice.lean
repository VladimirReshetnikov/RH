import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportPoints
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLatticePresentation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearedProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalInverseDenominator
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalSimultaneousApproximation
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalTwistExpansion

/-! # The exact rational lattice of a finite family of local bases

Only the inverses need a common denominator a. Patch the extended
points divided by a through D+a. Above that cutoff each prescription
is I/a and is therefore integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraLiftExchange (ratInv_identityMat)
open RationalDeterminantPrimeIntegral (subst_integral integral_normalize)
open RationalDivision (rationalEq_refl)
open RationalLatticePresentation (basisAt of_approximation)
open RationalLocalApproximation (patch subst_patch patch_at patch_away)
open RationalLocalEigenvalueCount (integral_scalarOfNat)
open RationalMatrixAlgebra
open RationalMatrixDenominator (family subst_family family_positive family_dvd invFamily
  inv_family_at subst_clear integral_multiple)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq integralRect_scaleMat
  wellFormedRect_scaleMat)
open RationalMatrixTraceAndProjectors (matSub subst_matSub integralRect_matSub)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv)
open RationalTwistFactor (reciprocal_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def inverseDen (L : PTm 2) (m D t : PTm n) :=
  family (invFamily L) m D (pairT m t)

ipra_subst inverseDen [subst_family,subst_pairT]

theorem inverse_cleared (L : PTm 2) (m D t p : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integralRect p
      (scaleMat (natCode (inverseDen L m D t)) (ratInv (point L p D m t) m) m m) m m := by
  ipra_rcases lt_or_le D p as gt | leD with [hp]
  · ipra_rw [point_gt L p D m t gt] using [subst_integralRect,subst_scaleMat,subst_ratInv]
    exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_refl _) (ratInv_identityMat m))
      (integralRect_scaleMat _ _ _ _ _ hp (integral_scalarOfNat _ _ hp)
        (integralRect_identityMat p m hp))
  have hd := family_dvd (invFamily L) m D (pairT m t) p leD
  ipra_rw [inv_family_at,←point_le L p D m t leD] at hd using [dvd,subst_clear,subst_ratInv]
  exact integral_multiple hp hd

private def dividedPoint (L : PTm 2) : PTm 2 :=
  let u := var 1
  let m := fstT u
  let v := sndT (sndT u)
  RationalLocalQuotient.quotient (fstT (sndT u)) (point L (var 0) (fstT v) m (sndT v)) m

private def pointArgs (m a D t : PTm n) := pairT m (pairT a (pairT D t))

ipra_subst pointArgs [subst_pairT]

private theorem dividedPoint_at (L : PTm 2) (m a D t p : PTm n) :
    Γ ⊢[PRAAx] inst2 (dividedPoint L) p (pointArgs m a D t) ≐ RationalLocalQuotient.quotient a (point L p D m t) m := by
  ipra_eval! [dividedPoint,pointArgs,RationalLocalQuotient.subst_quotient,subst_point]

def pointApprox (L : PTm 2) (m a D t : PTm n) :=
  patch (dividedPoint L) m m (D+a) (pointArgs m a D t)

ipra_subst pointApprox [subst_patch,subst_pointArgs]

theorem point_approx (L : PTm 2) (m a D t p : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] integralRect p
      (matSub (RationalLocalQuotient.quotient a (point L p D m t) m) (pointApprox L m a D t) m m) m m := by
  ipra_rcases lt_or_le (D+a) p as gt | leB with [hp,ha]
  · have ia := integral_normalize p a (ZT.ofNat one) hp ha
      (Common.not_dvd_of_lt ha (lt_of_le_of_lt (le_add_left _ _) gt))
    ipra_rw [← reciprocal_natCode ha] at ia using [subst_integral]
    ipra_rw [point_gt L p D m t (lt_of_le_of_lt (le_add_right _ _) gt)] using
      [subst_integralRect,subst_matSub,RationalLocalQuotient.subst_quotient]
    exact integralRect_matSub hp (integralRect_scaleMat _ _ _ _ _ hp ia (integralRect_identityMat _ _ hp))
      (patch_away _ _ _ _ _ _ hp gt)
  have d := patch_at (dividedPoint L) m m (D+a) (pointArgs m a D t) p hp leB
  ipra_rw [dividedPoint_at] at d using [subst_integralRect,subst_matSub]
  exact d

def pointBasis (L : PTm 2) (m D t : PTm n) :=
  let a := inverseDen L m D t
  RationalLatticePresentation.basis a (pointApprox L m a D t) m

ipra_subst pointBasis [RationalLatticePresentation.subst_basis,subst_inverseDen,subst_pointApprox]

theorem point_basis_at {L : PTm 2} {m D t p : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (v : Γ ⊢[PRAAx] validPoint L m D t) :
    Γ ⊢[PRAAx] basisAt p (pointBasis L m D t) (point L p D m t) m := by
  have ha := family_positive (Γ := Γ) (invFamily L) m D (pairT m t)
  exact of_approximation hp (valid_at hp v) ha (inverse_cleared L m D t p hp)
    (point_approx L m _ D t p hp ha)

#print axioms inverse_cleared
#print axioms point_approx
#print axioms subst_pointBasis
#print axioms point_basis_at

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
