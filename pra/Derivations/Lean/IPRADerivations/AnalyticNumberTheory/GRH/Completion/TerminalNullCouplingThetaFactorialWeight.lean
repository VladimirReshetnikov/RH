import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaBinWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCoefficients
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaScalar

/-! Convert factorial-scaled coefficients to coefficients cleared by degree.

The ratio at degree i+i and order i is p^i / i!. Multiply by i! in the
rational identity first, so no inversion of a nonunit is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Algebra.FiniteSeries.Coefficients (coeffScale)
open Primes (prime)
open Products (fact)
open TerminalJetExponential (divisor divisor_positive)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_commutative)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalNormalForm (normalize_well_formed)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open HeckeColengthResidueScalar (scalar_vector_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem exp_ratio_factorial (p i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (expRatio p (i+i) i) (natCode (fact i)) ≐ natCode (pw p i) := by
  have hd := divisor_positive p i hp
  unfold expRatio
  refine (multiply_commutative _ _).eqTrans ((scale_fraction _ _ _ hd).eqSymm.eqTrans ?_)
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (normalize_well_formed _ _ hd)
    (normalize_well_formed _ _ (le_refl one)) (normalize_preserves_value _ _ hd)
    (natCode_represents _) hd (le_refl one) ?_
  unfold divisor
  ipra_lc 𝔞 (fact i) * natEq (pw_add p i i)

theorem weight_factorial (p k i : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] rem (weight p k (i+i) i * fact i) (pw p k) ≐ rem (pw p i) (pw p k) := by
  have prod := VectorJet.multiply_natural (fact i) hp
    (scalar_residue p k _ hp (exp_ratio_integral p (i+i) i hp (le_refl _)))
  have eq := agree_congr (exp_ratio_factorial p i hp) (.eqRefl _) prod
  exact (SourceEvaluation.residues hp (q_agree_embed hp eq)).eqSymm

theorem factorial_weight_scale (p k F i A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffScale q F (weight p k (i+i) i) (coeffScale q F (fact i) A) ≐
      coeffScale q F (pw p i) A := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  exact (scalar_vector_multiply _ _ _ _ _ pos).eqTrans
    (scalar_residue_congr _ _ _ _ _ pos (weight_factorial _ _ _ hp))

#print axioms exp_ratio_factorial
#print axioms weight_factorial
#print axioms factorial_weight_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
