import IPRADerivations.Algebra.DividedPowers.QuadraticTaylorProduct
import IPRADerivations.Algebra.DividedPowers.CurveSecondOrder
import IPRADerivations.Algebra.DividedPowers.SignedTaylorReduction

/-! # Recover Taylor coefficients directly from the second-order recurrence -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Analysis.FiniteExponential (signedResidue)
open Coefficients TableRing

variable [Coefficients] [ModularCoefficients] [UnitReduction] {n : ℕ} {Γ : List (Fm PTm n)}

theorem second_order_taylor (p k F R S X d a A h x u v m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : Γ ⊢[PRAAx] le two (pw p k))
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hm : Γ ⊢[PRAAx] le m d) :
    let q := pw p k
    let c : TableContext Γ := ⟨q,F,R,S,d,hq,hF,hR⟩
    let V := scalarImage q F R S (signedResidue p k h)
    SecondOrderTheta c (constantTable c a ^ 2) 0 x u v (signedTable p k F R S d A) →
    (Γ ⊢[PRAAx] entry (curveSeries p k F R S X d a V) m ≐ quadraticTaylorAt p k F R S X m A h) := by
  intro q c V system
  refine curve_taylor_at p k F R S X d a A h m hp hq hF hR ?_ hm
  refine raw_taylor_of_reduction _ _ _ _ _ _ _ _ hq hF hR ?_
  refine curve_theta_of_second_order c a (coeffZero q F) (x := x) (u := u) (v := v) ?_
  rw [constant_table_zero]
  exact system

#print axioms second_order_taylor

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
