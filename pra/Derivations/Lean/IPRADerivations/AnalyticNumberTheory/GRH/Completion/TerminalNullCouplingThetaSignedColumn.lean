import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaThreeScalarCurve
import IPRADerivations.Algebra.DividedPowers.SignedTheta

/-! # Read signed derivatives through the rational residue program

The integer pairs in the recurrence can have two nonzero components.
Normalization of their signed value has the same modular image as the
direct difference of those components. -/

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
open LeanProofs.IPRA.Analysis
open RationalDeterminantPrimeIntegral (integral_normalize)
open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem signed_pair_image (p k F R S z : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] actionScalar (pw p k) F R S (signedResidue p k z) ≐
      pairImage (pw p k) F R S z := by
  let a := LogarithmExponentialCoefficients.value z
  have e := agree_congr (.eqRefl _) (normalized_integer a).eqSymm (basis_agreement p k z hp)
  have v := scalar_residue p k _ hp (integral_normalize p one a hp (le_refl one)
    (ValuationMul.not_dvd_one hp.andE₁))
  have eq := SourceEvaluation.residues hp (q_agree_embed hp (agree_chain hp e v))
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  refine scalar_residue_congr _ _ _ _ _ pos (eq.eqSymm.eqTrans ?_)
  unfold basisWeight
  ipra_rw [monus_succ _ zero,monus_zero] using [rem]

def integerTheta (C d : PTm n) := sequence readT (succ d) (integerHistory C d)
ipra_subst integerTheta [subst_sequence,subst_integerHistory]

theorem signed_integer_column (p k F R S d C : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] signedTable p k F R S d (integerTheta C d) ≐
      integerColumn readT (pw p k) F R S d C := by
  refine sequence_eq_of_entries _ _ _ _ _ ?_
  ipra_enter [hi] with [hp] using [subst_prime,subst_signedTable,subst_integerTheta,subst_integerColumn,pw]
  have live := Common.le_of_lt_succ hi
  refine (signed_table_at _ _ _ _ _ _ _ _ live).eqTrans ?_
  refine (signed_pair_image _ _ _ _ _ _ hp).eqTrans ?_
  exact (pair_image_congr _ _ _ _ (sequence_decode readT hi)).eqTrans
    (integer_column_at readT _ _ _ _ _ _ _ live).eqSymm

#print axioms signed_pair_image
#print axioms signed_integer_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
