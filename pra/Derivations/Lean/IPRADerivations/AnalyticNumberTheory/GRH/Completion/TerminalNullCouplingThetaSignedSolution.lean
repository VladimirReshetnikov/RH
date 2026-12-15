import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaSignedColumn
import IPRADerivations.Algebra.DividedPowers.SignedParameter

/-! # Supply the derivative tables for an arbitrary signed correction

The integer coefficient is −7h before reduction. The equality of
packed residue rows also identifies their slopes. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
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
open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num num_le)
open ModularArithmetic (primePowerInverse prime_power_inverse)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def thetaParameter (h : PTm n) := pairNegativeMultiple (num 7) h
ipra_subst thetaParameter [subst_pairNegativeMultiple,num]

theorem signed_parameter (c : TableContext Γ) (p k h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : c.q = pw p k) :
    constantTable c (pairImage c.q c.F c.R c.S (thetaParameter h)) =
      -(7 * tableScalar c (signedResidue p k h)) := by
  have e : tableScalar c (signedResidue p k h) =
      constantTable c (pairImage c.q c.F c.R c.S h) := by
    apply constant_table_congr
    rw [hq]
    exact signed_pair_image _ _ _ _ _ _ hp
  rw [e]
  simpa only [thetaParameter,Nat.cast_ofNat] using pair_negative_numeral c 7 h

theorem signed_solution (c : TableContext Γ) (p k h : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : c.q = pw p k) :
    let C := thetaParameter h
    let col := fun f => integerColumn 2 f c.q c.F c.R c.S c.N C
    let A := integerTheta 2 C c.N
    SecondOrderTheta c (-(7 * tableScalar c (signedResidue p k h))) 0
      (col readX) (col readY) (col readV) (signedTable p k c.F c.R c.S c.N A) := by
  intro C col A
  have eq : Γ ⊢[PRAAx] signedTable p k c.F c.R c.S c.N A ≐ col readT := by
    unfold col
    rw [hq]
    exact signed_integer_column _ _ _ _ _ _ _ hp
  rw [← signed_parameter c p k h hp hq]
  exact integer_second_order_of_column c 2 C _ eq

#print axioms signed_parameter
#print axioms signed_solution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
