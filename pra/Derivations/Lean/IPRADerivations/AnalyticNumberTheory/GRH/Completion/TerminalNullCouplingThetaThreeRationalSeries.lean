import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeSignedHistory
import IPRADerivations.Algebra.DividedPowers.RationalCurveSeries
import IPRADerivations.Analysis.Exponential.FiniteSeries.RationalThetaSeries

/-! # Rational representation of the whole inert curve series at three

The order d can be zero. Use the scalar balance at length one to
compare the two correcting weights even in that case. At order d
use it again to compare the differential equations. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Algebra.DividedPowers
open TableRing
open Cleared (curve_rational_series)
open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num num_le)
open ModularArithmetic (primePowerInverse prime_power_inverse)
open LeanProofs.IPRA.Analysis

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem three_rational_series (k d S : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let p : PTm n := num 3
    let q := pw p k
    let D := inertDegree p
    let R := weightedRoot q p (pred q * primePowerInverse p k two)
    let X := MonicBasis.basis q D one
    let j := primePowerInverse p k (num 32)
    let a := septicThreeCoefficient q D R S X j k
    let K := septicThreeRadical q D R S j k
    let V := septicThreeWeight q D R S K k
    let h := signedNatural (threeCorrection k)
    let Y := RationalQuadraticExponential.thetaSeries p d (thetaParameter 7 h) h
    Γ ⊢[PRAAx] curveSeries p k D R S X d a V ≐ scaledRationalSeries p k D R S X d Y := by
  intro p q D R X j a K V h Y
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  let hq := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw hk)
  let hD := le_trans Common.one_le_two (inert_three_width (Γ := Γ) (n := n))
  let hR := weighted_root_lt q p D (pred q * primePowerInverse p k two) (le_trans Common.one_le_two hq) hD
  let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
  let r := signedResidue p k h
  have weight : Γ ⊢[PRAAx] V ≐ actionScalar q D R S r :=
    three_signed_correction (atLength c one) K k r rfl hk
      (natural_three_balance (atLength c one) k rfl hk) (le_refl one)
  have sq : constantTable c a ^ 2 = -(7 * tableScalar c r) := by
    have eq : 7 * tableScalar c r = -(3 * constantTable c K) := natural_three_balance c k rfl hk
    rw [eq,neg_neg]
    exact (inert_three_curve k S d hk).2.1
  ipra_rw [weight] using [subst_curveSeries]
  refine curve_rational_series p k D R S X d a _ h hp hq hD hR ?_
  refine Cleared.raw_taylor_of_reduction _ _ _ _ _ _ _ _ hq hD hR ?_
  have system := signed_solution c 2 7 p k h hp rfl
  refine curve_theta_of_second_order c a (coeffZero q D)
    (x := integerColumn 2 readX q D R S d (thetaParameter 7 h))
    (u := integerColumn 2 readY q D R S d (thetaParameter 7 h))
    (v := integerColumn 2 readV q D R S d (thetaParameter 7 h)) ?_
  rw [sq,constant_table_zero]
  exact system

#print axioms three_rational_series

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
