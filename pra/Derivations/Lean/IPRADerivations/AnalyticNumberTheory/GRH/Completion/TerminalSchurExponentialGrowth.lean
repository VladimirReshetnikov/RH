import IPRADerivations.Combinatorics.Multinomial.MonomialBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryDirichletPayment
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialPowerTerm

/-! A finite exponential observation of the total normalized squared mass
bounds the Schur monomial at the same precision. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurExponentialGrowth

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded bounded_to_cleared)
open LeanProofs.IPRA.Analysis.GaussianDominantPairAlgebra (radiusPoint radius_power_represents radius_numerator_norm)
open LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (power)
open LeanProofs.IPRA.Analysis.GaussianRationalPolynomialExponential (scalarSum)
open LeanProofs.IPRA.Analysis.GaussianPositiveExponentialTermBound (actual_positive_fraction)
open LeanProofs.IPRA.Analysis.GaussianPositiveExponentialPowerTerm (finite_power_bound)
open LeanProofs.IPRA.Combinatorics.FactorialMajorization (factorials)
open LeanProofs.IPRA.Combinatorics.Multinomial.MonomialBound (powers)
open TwistThetaOrdinaryDirichletPayment (square_le_reflect)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem cleared_power (X Q D K A B : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hB : Γ ⊢[PRAAx] le one B)
    (degree : Γ ⊢[PRAAx] le D K)
    (expBound : Γ ⊢[PRAAx] bounded (scalarSum (radiusPoint X Q) K) A B) :
    Γ ⊢[PRAAx] le (B*pw X D) (fact D*A*pw Q D) := by
  have upper := finite_power_bound _ D K A B (actual_positive_fraction X Q hQ) degree hB expBound
  have c := bounded_to_cleared _ _ _ _ _ (pw_one_le hQ D) hB (radius_power_represents X Q D hQ) upper
  exact square_le_reflect _ _ (le_congr ((congrMul (.eqRefl _) (radius_numerator_norm _)).eqTrans (by ipra_ring))
    (by ipra_ring) c)

/-- Assume the sampled squared norms are `fᵢ/Q`, and evaluate the finite
exponential at their sum divided by `C/Z`. The returned inequality is the
cleared product bound at that same rational scale and sampling precision. -/
theorem finite (f d : PTm 2) (N x Q C Z K A B : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hC : Γ ⊢[PRAAx] le one C) (hB : Γ ⊢[PRAAx] le one B)
    (degree : Γ ⊢[PRAAx] le (ap2 (sumF d) N x) K)
    (expBound : Γ ⊢[PRAAx] bounded (scalarSum (radiusPoint (ap2 (sumF f) N x*Z) (Q*C)) K) A B) :
    let D := ap2 (sumF d) N x
    let P := ap2 (prodF (powers f d)) N x
    let F := ap2 (prodF (factorials d)) N x
    Γ ⊢[PRAAx] le (P*B*pw Z D) (F*A*pw (Q*C) D) := by
  intro D P F
  let S := ap2 (sumF f) N x
  have expPrice := cleared_power (S*Z) (Q*C) D K A B (Common.one_le_mul _ _ hQ hC) hB degree expBound
  have split := le_congr (congrMul (.eqRefl _) (pw_mul_bases S Z D)) (.eqRefl _) expPrice
  have base : Γ ⊢[PRAAx] le (P*fact D) (F*pw S D) := Combinatorics.Multinomial.MonomialBound.finite f d N x
  have middle : Γ ⊢[PRAAx] le (fact D*(P*B*pw Z D)) (F*(B*(pw S D*pw Z D))) :=
    le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_right (B*pw Z D) base)
  have bound : Γ ⊢[PRAAx] le (F*(B*(pw S D*pw Z D))) (fact D*(F*A*pw (Q*C) D)) :=
    le_congr (.eqRefl _) (by ipra_ring) (mul_le_mul_left F split)
  have pos : Γ ⊢[PRAAx] le one (fact D) := OrderTactics.factF_one_le _ _
  exact Common.mul_cancel_le pos (le_trans middle bound)

#print axioms finite

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurExponentialGrowth
