import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingRootFraction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSourcePrecision

/-! Separate the uncorrected exponential weight at precision 2d from the actual root numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 1340000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalArithmetic (multiply multiply_guard subst_multiply)
open RationalNormalForm (wellFormed)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open RationalDeterminantPrimeIntegral (integral integral_normalize)
open RationalSumConstants (multiply_one_right)
open GaussianRationalSyntheticBounds (natCode_multiply)
open RationalIntegerNormalization (normalize normalize_preserves_value subst_normalize)
open RationalNormalForm (normalize_well_formed)
open TerminalJetExponential (divisor divisor_positive subst_divisor)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def expWeight (p d L : PTm n) := scalarResidue p (d+d) (expRatio p d L)
ipra_subst expWeight [subst_scalarResidue,subst_expRatio]

theorem root_weight (p D d L : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (hL : Γ ⊢[PRAAx] le (L+L) d) :
    Γ ⊢[PRAAx] rem (expWeight p d L * pw p (rootOrder p D d L)) (pw p (d+d)) ≐
      rem (pw p d * naturalWeight p D d L) (pw p (d+d)) := by
  have left := VectorJet.multiply_natural (pw p (rootOrder p D d L)) hp
    (scalar_residue _ (d+d) _ hp (exp_ratio_integral _ _ _ hp hL))
  have right := scalar_residue _ d _ hp
    (unit_scale_degree p D d L _ hp hD hL (VectorJet.nat_integral _ one hp))
  have high := allowance_precision p (d+d) d _ _ hp
    (SpreadCodedPAdicIntegrality.sDivisible_congr_exp p _ (add_monus d d).eqSymm right)
  have eq := ((multiply_commutative _ _).eqTrans (root_fraction p D d L hp hD)).eqTrans
    ((multiply_congr ((natCode_congr (pw_add _ _ _)).eqTrans
      (natCode_multiply _ _).eqSymm) (.eqRefl _)).eqTrans (multiply_associative _ _ _))
  exact SourceEvaluation.residues hp (q_agree_embed hp (agree_chain hp
    (VectorJet.reverse_agreement hp (agree_congr eq (.eqRefl _) left))
    (agree_congr (.eqRefl _) (natCode_multiply _ _) high)))

#print axioms root_weight

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
