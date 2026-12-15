import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaTaylorCurve

/-! # Read a rational coefficient at an independent prime-power precision

The coefficient of order m is multiplied by p^m before taking the
residue. The parameter X contributes X^m afterwards. The hypothesis
compares the unscaled rational itself with the Taylor coefficient. -/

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

open TerminalJetExponential (inertDegree)
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num not_dvd_num num_le)
open ModularArithmetic (primePowerInverse prime_power_inverse)
open LeanProofs.IPRA.Analysis

open LeanProofs.IPRA.Foundations.SequenceComposition (sequence_eq_of_entries)
open RationalArithmetic (multiply subst_multiply)
open RationalDeterminantPrimeIntegral (integral)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def scaledRationalAt (p k F R S X m y : PTm n) :=
  let q := pw p k
  let r := scalarResidue p k (multiply (natCode (pw p m)) y)
  scalarVector q F r (monicPower q F R S X m)
ipra_subst scaledRationalAt [pw,subst_scalarResidue,subst_multiply,subst_natCode,subst_scalarVector,
  subst_monicPower]

theorem taylor_rational_at (p k F R S X m A h y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p)
    (e : Γ ⊢[PRAAx] y ≐ RationalQuadraticExponential.coefficient p m A h) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p m)) y) ⋏
      taylorAt p k F R S X m A h ≐ scaledRationalAt p k F R S X m y := by
  have u := agree_congr (RationalAlgebra.multiply_congr (.eqRefl _) e.eqSymm) (.eqRefl _)
    (taylor_sum p k m A h hp)
  have v := integral_of_scalar_agreement hp (RationalArithmetic.multiply_guard _ _)
    (VectorJet.nat_integral _ _ hp) u
  have r := scalar_residue p k _ hp v
  have eq := SourceEvaluation.residues hp (q_agree_embed hp
    (agree_chain hp (VectorJet.reverse_agreement hp u) r))
  exact .andI v (scalar_residue_congr _ _ _ _ _
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) k) eq)

#print axioms taylor_rational_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
