import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorScalarCorrection

/-! # Realize a computed residue as a signed local input -/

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
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open GaussianRationalSyntheticBounds (natCode natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signedNatural (r : PTm n) := LogarithmExponentialCoefficients.code (ZT.ofNat r)
@[simp] theorem subst_signedNatural {m : ℕ} (σ : Fin n → PTm m) (r : PTm n) :
    Syn.subst σ (signedNatural r) = signedNatural (Syn.subst σ r) := by
  change Syn.subst σ (pairT r zero) = pairT (Syn.subst σ r) zero
  simp only [subst_pairT,PTm.subst_zero]

theorem signed_natural_scalar (c : TableContext Γ) (p k r : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hq : c.q = pw p k) :
    tableScalar c (signedResidue p k (signedNatural r)) = tableScalar c r := by
  let z := LogarithmExponentialCoefficients.value (signedNatural r)
  have e : Γ ⊢[PRAAx] normalize z one ≐ natCode r := by
    apply RationalFiniteSum.canonical_equal _ _ _ _ _ _
      (normalize_well_formed _ _ (le_refl one)) (normalize_well_formed _ _ (le_refl one))
      (normalize_preserves_value _ _ (le_refl one)) (natCode_represents r)
      (le_refl one) (le_refl one)
    unfold z signedNatural
    ipra_lc LogarithmExponentialCoefficients.eval_value_code (Γ := Γ) (ZT.ofNat r)
  have v := scalar_residue p k _ hp (integral_normalize p one z hp (le_refl one)
    (ValuationMul.not_dvd_one hp.andE₁))
  have eq := SourceEvaluation.residues hp (q_agree_embed hp (agree_congr e (.eqRefl _) v))
  refine constant_table_congr c (scalar_residue_congr c.q c.F _ _ _ (table_modulus_pos c) ?_)
  rw [hq]
  exact eq.eqSymm

theorem natural_three_balance (c : TableContext Γ) (k : PTm n)
    (hq : c.q = pw (num 3) k) (hk : Γ ⊢[PRAAx] le one k) :
    let j := primePowerInverse (num 3) k (num 32)
    let K := septicThreeRadical c.q c.F c.R c.S j k
    let h := signedNatural (threeCorrection k)
    7 * tableScalar c (signedResidue (num 3) k h) = -(3 * constantTable c K) := by
  intro j K h
  have hp : Γ ⊢[PRAAx] prime (num 3) := prime_num 3 1 (by decide) (by decide) (by decide)
  rw [signed_natural_scalar c _ _ _ hp hq]
  exact three_correction_balance c k hq hk

#print axioms signed_natural_scalar
#print axioms natural_three_balance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
