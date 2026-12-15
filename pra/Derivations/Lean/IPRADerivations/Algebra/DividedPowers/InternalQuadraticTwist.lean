import IPRADerivations.Algebra.FiniteSeries.SquareIntegralTwist
import IPRADerivations.Algebra.DividedPowers.CurveMixedTwist
import IPRADerivations.Algebra.DividedPowers.QuadraticWeight
import IPRADerivations.Algebra.FiniteSeries.QuadraticSeeds

/-! # Integral twist from an internal quadratic symmetry

Choose a primitive lifted speed and an inverse norm in the coefficient
algebra itself. The theta shift and the quadratic correction use the
same coefficient β. No division by the parameter X is required. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.Cleared

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence subst_sequence sequence_decode)
open Coefficients OrdinaryRing

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}
open TableRing
open LeanProofs.IPRA.Algebra.PolynomialWords (noRoot noRoot_not_dvd)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (odd_power)

variable [ModularCoefficients] [MonicCoefficients] [CoordinateCoefficients] [UnitReduction]

theorem internal_quadratic_twist (p k F R S X d a α δ β b P : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) (hk : Γ ⊢[PRAAx] le (succ d) k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (div : let q := pw p k
      Γ ⊢[PRAAx] indexDivisible p F (succ d)
        (jetRescale q F R S (succ d) X (translatedCoordinate p k F R S d a)))
    (odd : Γ ⊢[PRAAx] rem p two ≐ one) (miss : Γ ⊢[PRAAx] noRoot p δ) :
    let q := pw p k
    let hq := le_trans hp.andE₁ (le_base_pw (le_trans (Common.one_le_succ d) hk))
    let c : TableContext Γ := ⟨q,F,R,S,d,hq,hF,hR⟩
    FixedCoefficient c α →
    (Γ ⊢[PRAAx] coeffMul q F R S α α ≐ coeffScale q F (pred q) (coeffScalar q F R S δ)) →
    FixedCoefficient c β →
    (Γ ⊢[PRAAx] entry P zero ≐ coeffUnit q F R S) →
    curveThetaTest c a (coeffZero q F) α δ b P (constantTable c (quadraticShift q F δ β)) →
    ∃ z g : PTm n, Γ ⊢[PRAAx] squareIntegralTwist p k F R S d z g
      (curveSeries p k F R S X d a (quadraticWeight q F p β)) := by
  intro q hq c fixed square slope init test
  have seeds := quadratic_seeds hp (le_trans (Common.one_le_succ d) hk) hF hR miss fixed square
  have order := seeds.andE₂.andE₂.andE₂
  have balance := TableRing.quadratic_balance c p δ α β hd (odd_power p k odd) slope square
  have norm : FixedCoefficient c (quadraticWeight q F p β) := ((slope.scale p).scale _).scale _
  exact ⟨_, _, .andI seeds.andE₂.andE₂.andE₁ (.andI order.andE₂.andE₁
    (curve_mixed_twist p k F R S X d a _ α δ _ _ _ b P _ _ hp hd hk hF hR
      div fixed square odd (noRoot_not_dvd (le_trans Common.one_le_two hp.andE₁) miss)
      order.andE₂.andE₂ order.andE₁ init norm.normalized balance.andE₁ balance.andE₂ test))⟩

#print axioms internal_quadratic_twist

end LeanProofs.IPRA.Algebra.DividedPowers.Cleared
