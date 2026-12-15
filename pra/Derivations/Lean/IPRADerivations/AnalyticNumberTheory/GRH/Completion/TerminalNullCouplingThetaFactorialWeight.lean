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
open HeckeColengthResidueScalar (scalar_vector_multiply)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factorial_weight_scale (p k F i A : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let q := pw p k
    Γ ⊢[PRAAx] coeffScale q F (weight p k (i+i) i) (coeffScale q F (fact i) A) ≐
      coeffScale q F (pw p i) A := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  exact (scalar_vector_multiply _ _ _ _ _ pos).eqTrans
    (scalar_residue_congr _ _ _ _ _ pos (weight_factorial _ _ _ hp))

#print axioms factorial_weight_scale

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
