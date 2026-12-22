import IPRADerivations.Analysis.Exponential.FiniteSeries.FiniteExponential
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.RationalSignedInteger
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianBudgets.GaussianRationalSyntheticBounds

/-! # Signed powers as canonical rational numbers -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.FiniteExponential

open_ipra
open LogarithmExponentialCoefficients (value)
open RationalIntegerNormalization (normalize)
open RationalArithmetic (multiply)
open RationalSignedInteger (normalize_one_congr normalize_one_mul)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem normalized_power_zero (x : PTm n) :
    Γ ⊢[PRAAx] normalize (power x zero) one ≐ natCode one :=
  normalize_one_congr (power_zero x)

theorem normalized_power_succ (x j : PTm n) :
    Γ ⊢[PRAAx] normalize (power x (succ j)) one ≐
      multiply (normalize (power x j) one) (normalize (value x) one) :=
  (normalize_one_congr (power_succ x j)).eqTrans (normalize_one_mul _ _).eqSymm

#print axioms normalized_power_zero
#print axioms normalized_power_succ

end LeanProofs.IPRA.Analysis.FiniteExponential
