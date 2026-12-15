import IPRADerivations.Algebra.DividedPowers.SecondOrderTaylor
import IPRADerivations.Algebra.DividedPowers.SepticThreeSigned
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaUnitAction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaInertThreeComputed
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaWeightedPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorTarget

/-! # A Taylor test for the curve used by the inert construction at three

The comparison uses only signed input data, the square root K and
a second-order differential system. It avoids the lift of the fourth
root used internally to construct the curve. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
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
open Cleared (signedTable second_order_taylor)
open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num num_le)
open ModularArithmetic (primePowerInverse prime_power_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem three_curve_taylor (d S A h x u v : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
    let p : PTm n := num 3
    let k := d+d
    let q := pw p k
    let D := inertDegree p
    let R := weightedRoot q p (pred q * primePowerInverse p k two)
    let X := MonicBasis.basis q D one
    let j := primePowerInverse p k (num 32)
    let a := septicThreeCoefficient q D R S X j k
    let K := septicThreeRadical q D R S j k
    let V := septicThreeWeight q D R S K k
    let hq := le_trans (num_le (a := 2) (b := 3) (by decide)) (le_base_pw (le_trans hd (le_add_right d d)))
    let hD := le_trans Common.one_le_two (inert_three_width (Γ := Γ) (n := n))
    let hR := weighted_root_lt q p D (pred q * primePowerInverse p k two) (le_trans Common.one_le_two hq) hD
    let c : TableContext Γ := ⟨q,D,R,S,d,hq,hD,hR⟩
    let r := tableScalar c (signedResidue p k h)
    7 * r = -(3 * constantTable c K) →
    SecondOrderTheta c (-(7 * r)) 0 x u v (signedTable p k D R S d A) →
    (Γ ⊢[PRAAx] entry (curveSeries p k D R S X d a V) d ≐ taylorVector p D d R S A h) := by
  intro p k q D R X j a K V hq hD hR c r balance system
  have hk := le_trans hd (le_add_right d d)
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  have weight := three_signed_correction c K k (signedResidue p k h) rfl hk balance hd
  have sq : constantTable c a ^ 2 = -(7 * r) := by
    rw [balance,neg_neg]
    exact (inert_three_curve k S d hk).2.1
  rw [← sq] at system
  refine Prf.eqTrans ?_ (second_order_taylor p k D R S X d a A h x u v d hp hq hD hR (le_refl d) system)
  change Γ ⊢[PRAAx] entry (curveSeries p k D R S X d a V) d ≐
    entry (curveSeries p k D R S X d a (actionScalar q D R S (signedResidue p k h))) d
  change Γ ⊢[PRAAx] V ≐ actionScalar q D R S (signedResidue p k h) at weight
  ipra_rw [weight] using [subst_entry,subst_curveSeries]

#print axioms three_curve_taylor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
