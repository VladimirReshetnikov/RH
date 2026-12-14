import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingLocalSource

/-! Paying the exact valuation of p^m m! gives an integral correction
whose residue clears the original exponential denominator. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open TerminalJetExponential (factorialCost divisor divisor_positive divisor_value)
open RationalDeterminantPrimeIntegral (integral)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_commutative)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open GaussianRationalSyntheticBounds (natCode natCode_congr natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem correction_integral (p m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] integral p (expRatio p (factorialCost p m) m) :=
  graded_fraction_integral _ _ _ _ hp (divisor_positive p m hp)
    (le_congr (divisor_value p m hp).eqSymm (.eqRefl _) (le_refl _))

private theorem clear_ratio (p a m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (expRatio p a m) (natCode (divisor p m)) ≐ natCode (pw p a) := by
  have hd := divisor_positive p m hp
  unfold expRatio
  refine (multiply_commutative _ _).eqTrans ((scale_fraction _ _ _ hd).eqSymm.eqTrans ?_)
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ hd)
    (normalize_well_formed _ _ (le_refl one)) (normalize_preserves_value _ _ hd)
    (natCode_represents _) hd (le_refl one) ?_
  ipra_lc

theorem correction_ratio (p k m : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let t := scalarResidue p k (expRatio p (factorialCost p m) m)
    Γ ⊢[PRAAx] rem (divisor p m * t) (pw p k) ≐ rem (pw p (factorialCost p m)) (pw p k) := by
  have prod := VectorJet.multiply_natural (divisor p m) hp
    (scalar_residue _ k _ hp (correction_integral p m hp))
  have eq := agree_congr (clear_ratio _ _ _ hp) (natCode_congr (mul_comm _ _)) prod
  exact (SourceEvaluation.residues hp (q_agree_embed hp eq)).eqSymm

#print axioms correction_integral
#print axioms correction_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
