import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearDegreeValue
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialDiagonal

/-! The divided-power normalization agrees with the scalar exponential
coefficients. Their common generating function is invariant under transpose. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Products (fact)
open GaussianRationalHorner (qmul subst_qmul qadd)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalReciprocal (power)
open GaussianRationalPolynomialExponential (inverseFactorial factorial_positive
  inverse_factorial_canonical inverse_factorial_represents)
open RationalGaussianEmbedding (embed_canonical embed_from_representation)
open RationalIntegerNormalization (normalize_preserves_value)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem reciprocal_factorial (k : PTm n) :
    Γ ⊢[PRAAx] reciprocalWeight (fact k) ≐ inverseFactorial k :=
  GaussianRationalHorner.canonical_unique _ _ _ _ (embed_canonical _) (inverse_factorial_canonical _)
    (factorial_positive _) (embed_from_representation _ (ZT.ofNat one) _
      (normalize_preserves_value _ _ (factorial_positive _))) (inverse_factorial_represents _)

theorem exponential_pairing_transpose (M m N U x y k : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U) :
    Γ ⊢[PRAAx] GaussianScalarExponentialDiagonal.coefficient (linearPairing M m N x y) k ≐
      GaussianScalarExponentialDiagonal.coefficient (linearPairing (sparseTranspose M m N U) N U y x) k :=
  GaussianScalarExponentialDiagonal.coefficient_congr
    (linear_pairing_transpose _ _ _ _ _ _ h) (.eqRefl _)

theorem divided_pairing_transpose (M m N U x y k : PTm n)
    (h : Γ ⊢[PRAAx] linearInRange M m N U) :
    Γ ⊢[PRAAx] qmul (reciprocalWeight (fact k)) (power (linearPairing M m N x y) k) ≐
      qmul (reciprocalWeight (fact k)) (power (linearPairing (sparseTranspose M m N U) N U y x) k) := by
  ipra_rw [reciprocal_factorial k] using [subst_qmul]
  exact exponential_pairing_transpose _ _ _ _ _ _ _ h

#print axioms reciprocal_factorial
#print axioms exponential_pairing_transpose
#print axioms divided_pairing_transpose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
