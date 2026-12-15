import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeCurveTaylor

/-! # A single second-order test for the computed curve at three

The signed quadratic input here represents a residue at the local
precision. Its value in characteristic zero need not be the original
global parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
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
open Cleared (signedTable)
open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num num_le)
open ModularArithmetic (primePowerInverse prime_power_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem computed_three_curve (d S A x u v : PTm n) (hd : Γ ⊢[PRAAx] le one d) :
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
    let h := signedNatural (threeCorrection k)
    let r := tableScalar c (threeCorrection k)
    SecondOrderTheta c (-(7 * r)) 0 x u v (signedTable p k D R S d A) →
    (Γ ⊢[PRAAx] entry (curveSeries p k D R S X d a V) d ≐ taylorVector p D d R S A h) := by
  intro p k q D R X j a K V hq hD hR c h r system
  have hp : Γ ⊢[PRAAx] prime p := prime_num 3 1 (by decide) (by decide) (by decide)
  refine three_curve_taylor d S A h x u v hd
    (natural_three_balance c k rfl (le_trans hd (le_add_right d d))) ?_
  change SecondOrderTheta c (-(7 * tableScalar c (signedResidue p k h))) 0 x u v _
  unfold h
  rw [signed_natural_scalar c p k _ hp rfl]
  exact system

#print axioms computed_three_curve

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
