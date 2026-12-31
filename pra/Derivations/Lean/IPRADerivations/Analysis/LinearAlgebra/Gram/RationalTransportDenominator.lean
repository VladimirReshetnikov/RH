import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportPoints
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalClearedProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalInverseDenominator

/-! # One denominator for all integral changes between two local points

If g(t)⁻¹ γ g(u) is integral at each prime, the local factors
g(t) and g(u)⁻¹ suffice to clear γ. In particular the denominator
depends only on the points, independently of the candidate γ. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 35000

namespace LeanProofs.IPRA.Analysis.RationalDoubleCoset

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerRect rectTests integer_of_rectTests)
open RationalLocalEigenvalueCount (integral_scalarOfNat)
open RationalLocalInversion (scaleMat integralRect_scaleMat wellFormedRect_scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalMatrixDenominator (subst_clear pointDen subst_pointDen point_den_dvd integral_sandwich)
open RationalMatrixScaling (scaleMat_congr_matEq)
open RationalPositiveDefiniteInverse (ratInv subst_ratInv)
open RationalSignedInteger (natCode subst_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {L : PTm 2} {p m D γ t u : PTm n}

theorem change_cleared_at (hp : Γ ⊢[PRAAx] prime p) (vt : Γ ⊢[PRAAx] validPoint L m D t)
    (vu : Γ ⊢[PRAAx] validPoint L m D u)
    (k : Γ ⊢[PRAAx] integralRect p (changeAt L p m D γ t u) m m) :
    Γ ⊢[PRAAx] integralRect p (scaleMat (natCode (pointDen L m D t u)) γ m m) m m := by
  ipra_rcases lt_or_le D p as gt | leD with [hp,vt,vu,k]
  · refine integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm (change_away L γ m t u gt))) ?_
    exact integralRect_scaleMat _ _ _ _ _ hp (integral_scalarOfNat _ _ hp) k
  have ds := point_den_dvd L m D t u p leD
  ipra_rw [←point_le L p D m t leD,←point_le L p D m u leD] at ds using
    [dvd,subst_clear,subst_ratInv]
  have eq := transport_sandwich γ (valid_at hp vt) (valid_at hp vu)
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (scaleMat_congr_matEq (rationalEq_refl _) (matEq_symm eq))
    (integral_sandwich hp ds.andE₁ ds.andE₂ k)

theorem transport_denominator (vt : Γ ⊢[PRAAx] validPoint L m D t)
    (vu : Γ ⊢[PRAAx] validPoint L m D u)
    (f : Γ ⊢[PRAAx] integralThrough L m D γ t u (D+succ γ)) :
    Γ ⊢[PRAAx] integerRect (scaleMat (natCode (pointDen L m D t u)) γ m m) m m := by
  apply integer_of_rectTests
  ipra_enter [_bound,hp] with [vt,vu,f] using [rectTests,subst_pointDen,subst_validPoint,
    subst_integralThrough,subst_prime,subst_scaleMat,subst_natCode,subst_integralRect]
  exact change_cleared_at hp vt vu (change_integral f hp)

#print axioms change_cleared_at
#print axioms transport_denominator

end LeanProofs.IPRA.Analysis.RationalDoubleCoset
