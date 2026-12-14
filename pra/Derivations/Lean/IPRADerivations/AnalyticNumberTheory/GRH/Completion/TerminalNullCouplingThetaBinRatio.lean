import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaCorrectionSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMultinomial

/-! Split one exponential coefficient into the two coefficients in
a binomial expansion, keeping the two clearing exponents independent. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.Binomial (binom)
open Primes (prime)
open GaussianRationalSyntheticBounds (natCode natCode_represents)
open RationalArithmetic (multiply multiply_guard)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalRepresentations (represents_multiply)
open TerminalJetExponential (divisor divisor_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem bin_ratio (p d v i j : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] multiply (expRatio p d (i+j)) (natCode (binom (i+j) i * pw p v)) ≐
      multiply (expRatio p d i) (expRatio p v j) := by
  have split : Γ ⊢[PRAAx] divisor p (i+j) ≐ divisor p i * divisor p j * binom (i+j) i := by
    unfold divisor
    ipra_rw [pw_add,split_factorial]
    ipra_ring
  have ht := divisor_positive p (i+j) hp
  have hi := divisor_positive p i hp
  have hj := divisor_positive p j hp
  unfold expRatio
  refine RationalFiniteSum.canonical_equal _ _ _ _ _ _ (multiply_guard _ _) (multiply_guard _ _)
    (represents_multiply _ _ _ _ _ _ (normalize_preserves_value _ _ ht) (natCode_represents _))
    (represents_multiply _ _ _ _ _ _ (normalize_preserves_value _ _ hi) (normalize_preserves_value _ _ hj))
    (Common.one_le_mul _ _ ht (le_refl one)) (Common.one_le_mul _ _ hi hj) ?_
  ipra_lc -𝔞 (pw p d * pw p v) * natEq split

#print axioms bin_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
