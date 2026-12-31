import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSchurExponentialGrowth
import IPRADerivations.Analysis.Exponential.PositiveAxis.FiniteEstimates.GaussianPositiveExponentialOrder

/-! Fund the finite Schur growth estimate on the original squared-mass
ball with the rational scale `(1 + 1/L)·T`. The exponential argument
is exactly bounded by `2·L·R`. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurBallGrowth

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Analysis.GaussianRationalMetric (bounded)
open LeanProofs.IPRA.Analysis.GaussianDominantPairAlgebra (radiusPoint)
open LeanProofs.IPRA.Analysis.GaussianRationalPolynomialExponential (scalarSum scalarBody)
open LeanProofs.IPRA.Analysis.GaussianPositiveExponentialTermBound (actual_positive_fraction)
open LeanProofs.IPRA.Analysis.GaussianPositiveExponentialOrder (original_fraction_order)
open LeanProofs.IPRA.Analysis.GaussianPositiveExponentialProduct (positive_scalar_sum)
open LeanProofs.IPRA.Analysis.GaussianPositiveScalarProductBound (product_bound_monotone)
open LeanProofs.IPRA.Analysis.GaussianRationalReciprocal (bound_congr qone)
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (one_mul_canonical)
open LeanProofs.IPRA.Combinatorics.FactorialMajorization (factorials)
open LeanProofs.IPRA.Combinatorics.Multinomial.MonomialBound (powers)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem positive_bound (a b c d K A B : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hd : Γ ⊢[PRAAx] le one d) (hB : Γ ⊢[PRAAx] le one B)
    (cmp : Γ ⊢[PRAAx] le (a*d) (c*b))
    (bound : Γ ⊢[PRAAx] bounded (scalarSum (radiusPoint c d) K) A B) :
    Γ ⊢[PRAAx] bounded (scalarSum (radiusPoint a b) K) A B := by
  let p := radiusPoint a b
  let q := radiusPoint c d
  let u := scalarSum p K
  let v := scalarSum q K
  have cu : Γ ⊢[PRAAx] GaussianRationalHorner.canonical u :=
    GaussianRationalFiniteSum.sum_canonical scalarBody (succ K) p
  have cv : Γ ⊢[PRAAx] GaussianRationalHorner.canonical v :=
    GaussianRationalFiniteSum.sum_canonical scalarBody (succ K) q
  have hp := positive_scalar_sum p K (actual_positive_fraction a b hb)
  have hq := positive_scalar_sum q K (actual_positive_fraction c d hd)
  have order := original_fraction_order a b c d K hb hd cmp
  exact bound_congr (one_mul_canonical u cu) (.eqRefl _) (.eqRefl _)
    (product_bound_monotone qone u v A B hB cu cv hp hq.andE₁ order
      (bound_congr (one_mul_canonical v cv).eqSymm (.eqRefl _) (.eqRefl _) bound))

/-- With `fᵢ/Q` the squared masses and `T/U` the common period scale,
transport `∑ fᵢ/Q ≤ (T/U)(2L+2)·R/H` to the estimate for all powers.
The finite exponential is observed only at `2L·R/H`, independently
of the individual rows. -/
theorem finite (f d : PTm 2) (N x Q T U L R H K A B : PTm n)
    (hQ : Γ ⊢[PRAAx] le one Q) (hT : Γ ⊢[PRAAx] le one T) (hL : Γ ⊢[PRAAx] le one L)
    (hH : Γ ⊢[PRAAx] le one H) (hB : Γ ⊢[PRAAx] le one B)
    (degree : Γ ⊢[PRAAx] le (ap2 (sumF d) N x) K)
    (mass : Γ ⊢[PRAAx] le (ap2 (sumF f) N x*U*H) (Q*T*(two*L+two)*R))
    (expBound : Γ ⊢[PRAAx] bounded (scalarSum (radiusPoint (two*L*R) H) K) A B) :
    let D := ap2 (sumF d) N x
    let P := ap2 (prodF (powers f d)) N x
    let F := ap2 (prodF (factorials d)) N x
    Γ ⊢[PRAAx] le (P*B*pw (U*L) D) (F*A*pw (Q*(T*(L+one))) D) := by
  intro D P F
  let S := ap2 (sumF f) N x
  let C := T*(L+one)
  let Z := U*L
  have hC : Γ ⊢[PRAAx] le one C := by ipra_pos [hT,hL] using [C]
  have hQC := Common.one_le_mul _ _ hQ hC
  have normalize : Γ ⊢[PRAAx] le (S*Z*H) (two*L*R*(Q*C)) :=
    le_congr (by dsimp only [S,Z]; ipra_ring) (by dsimp only [C]; ipra_ring) (mul_le_mul_right L mass)
  exact TerminalSchurExponentialGrowth.finite f d N x Q C Z K A B hQ hC hB degree
    (positive_bound (S*Z) (Q*C) (two*L*R) H K A B hQC hH hB normalize expBound)

#print axioms finite

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalSchurBallGrowth
