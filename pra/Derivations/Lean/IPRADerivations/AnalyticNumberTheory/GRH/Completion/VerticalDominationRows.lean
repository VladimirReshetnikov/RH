import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalWindowFamily
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.VerticalDominationPower

/-!
# The weights of the window along a vertical path: the sharp rows

Notation of `VerticalWindowFamily`: `verticalWeight W a Kp` at the node `i` and the stage datum
`(t, x)` is `w_i(t,x) = W_i(x)·λ_i(x)^t`, `λ_i(x) = E_{K+1}(a_i(x)/2)`, `K = Kp(x)`. Here the
arguments are purely imaginary on the node range (the step vector of the path is purely imaginary
and the nodes are real):

  `imaginaryTerms a N x`:  for every `i < N`,  `conj (a_i(x)) ≐ −a_i(x)`
  (`GaussianExponentialImaginaryAxis.imaginary`).

Then `|λ_i| ≤ (2^p+1)/2^p` at the degree `Kp(x) ≐ anchorDegree R p`
(`VerticalDominationPower.step_factor_sharp`), and the weights do not grow along the path beyond
the factor `(1 + 2^-p)^t`.

## Results

* `imaginary_term_at`: the instance of `imaginaryTerms` at a node `i < N`;
* `lift_imaginary`: `imaginaryTerms a N x` gives `imaginaryTerms (lift a) N (t, x)`;
* `sharp_weight_node`, `sharp_weight_rows`: **`|w_i(t,x)| ≤ Wn·(2^p+1)^t/(Wd·(2^p)^t)`** for
  `i < N`, from `|W_i(x)| ≤ Wn/Wd`, `|a_i(x)| ≤ R`, `imaginaryTerms a N x`, `1 ≤ R`, `1 ≤ Wd`,
  `Kp(x) ≐ anchorDegree R p`: the sharp replacement of `VerticalWindowFamily.crude_weight_rows`
  (`|w_i(t,x)| ≤ Wn·(3^R)^t/Wd`);
* `unit_weight_node`, `unit_weight_rows`: **`|w_i(t,x)| ≤ 3·Wn/Wd`** at every stage `t ≤ 2^p`:
  item (i) of `VerticalWindowFamily.verticalStageBody` with the constants `(Wn·3, Wd)`, the same at
  every stage of a path of at most `2^p` steps.

Not proved here (named hypotheses): `imaginaryTerms a N x`, `1 ≤ R`, `1 ≤ Wd`, the degree equation
`Kp(x) ≐ anchorDegree R p`, the rows `|W_i(x)| ≤ Wn/Wd` and `|a_i(x)| ≤ R`, and `t ≤ 2^p` in the
last item. Items (ii) and (iii) of `verticalStageBody` are not touched.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalDominationRows

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianExponentialImaginaryAxis (imaginary subst_imaginary imaginary_congr)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianUniformFiniteSumBound (summandsBounded subst_summandsBounded summand_bound_at)
open AnchorGermOverlap (anchorDegree subst_anchorDegree)
open WideTransformCharts (lift lift_eq)
open VerticalWindowFamily (verticalWeight vertical_weight_at)
open VerticalDominationPower (step_power_sharp step_power_three)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Purely imaginary arguments on the node range -/

/-- Every argument `a_i(x)`, `i < N`, is purely imaginary. -/
def imaginaryTerms (a : PTm 2) (N x : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ imaginary (inst2 a (var 0) (Syn.shift x)))

ipra_subst imaginaryTerms [Syn.subst_shift, Syn.shift_subst]

theorem imaginary_term_at (a : PTm 2) (N x i : PTm n)
    (h : Γ ⊢[PRAAx] imaginaryTerms a N x) (hi : Γ ⊢[PRAAx] lt i N) :
    Γ ⊢[PRAAx] imaginary (inst2 a i x) := by
  have rule : Γ ⊢[PRAAx] lt i N ⟶ imaginary (inst2 a i x) := by
    simpa [imaginaryTerms] using h.allE i
  exact .impE rule hi

/-- The arguments at the stage datum `(t, x)` are those at `x`. -/
theorem lift_imaginary (a : PTm 2) (N t x : PTm n) (h : Γ ⊢[PRAAx] imaginaryTerms a N x) :
    Γ ⊢[PRAAx] imaginaryTerms (lift a) N (pairT t x) := by
  unfold imaginaryTerms
  ipra_enter [hi] with [h] using [subst_imaginaryTerms, subst_pairT]
  exact imaginary_congr (lift_eq a (var 0) _ _).eqSymm (imaginary_term_at a _ _ (var 0) h hi)

/-! ### The sharp rows -/

theorem sharp_weight_node (W a : PTm 2) (Kp : PTm 1) (i t x R p Wn Wd : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hWd : Γ ⊢[PRAAx] le one Wd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p)
    (hw : Γ ⊢[PRAAx] bounded (inst2 W i x) Wn Wd)
    (ha : Γ ⊢[PRAAx] bounded (inst2 a i x) R one) (himag : Γ ⊢[PRAAx] imaginary (inst2 a i x)) :
    Γ ⊢[PRAAx] bounded (inst2 (verticalWeight W a Kp) i (pairT t x))
      (Wn*pw (pw two p+one) t) (Wd*pw (pw two p) t) :=
  bound_congr (vertical_weight_at W a Kp i t x).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product _ _ Wn Wd _ _ hWd (pw_one_le (pw_one_le Common.one_le_two p) t) hw
      (step_power_sharp (inst2 a i x) R p (inst1 Kp x) t hR hK ha himag))

/-- **The sharp bound of the weights at the stage `t`**:
`|w_i(t,x)| ≤ Wn·(2^p+1)^t/(Wd·(2^p)^t)`. -/
theorem sharp_weight_rows (W a : PTm 2) (Kp : PTm 1) (N t x R p Wn Wd : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hWd : Γ ⊢[PRAAx] le one Wd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p)
    (rowsW : Γ ⊢[PRAAx] summandsBounded W N x Wn Wd)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a N x) :
    Γ ⊢[PRAAx] summandsBounded (verticalWeight W a Kp) N (pairT t x)
      (Wn*pw (pw two p+one) t) (Wd*pw (pw two p) t) := by
  unfold summandsBounded
  ipra_enter [hi] with [hR, hWd, hK, rowsW, rowsA, imagA] using [subst_summandsBounded, subst_pairT,
    subst_imaginaryTerms, subst_anchorDegree]
  exact sharp_weight_node W a Kp (var 0) _ _ _ _ _ _ hR hWd hK
    (summand_bound_at W _ _ _ _ (var 0) rowsW hi) (summand_bound_at a _ _ _ _ (var 0) rowsA hi)
    (imaginary_term_at a _ _ (var 0) imagA hi)

/-! ### The rows on a path of at most `2^p` steps -/

theorem unit_weight_node (W a : PTm 2) (Kp : PTm 1) (i t x R p Wn Wd : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hWd : Γ ⊢[PRAAx] le one Wd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p) (ht : Γ ⊢[PRAAx] le t (pw two p))
    (hw : Γ ⊢[PRAAx] bounded (inst2 W i x) Wn Wd)
    (ha : Γ ⊢[PRAAx] bounded (inst2 a i x) R one) (himag : Γ ⊢[PRAAx] imaginary (inst2 a i x)) :
    Γ ⊢[PRAAx] bounded (inst2 (verticalWeight W a Kp) i (pairT t x)) (Wn*num 3) Wd :=
  bound_congr (vertical_weight_at W a Kp i t x).eqSymm (.eqRefl _) (Common.mul_one_right Wd)
    (bounded_product _ _ Wn Wd _ _ hWd (le_refl one) hw
      (step_power_three (inst2 a i x) R p (inst1 Kp x) t hR hK ha himag ht))

/-- **`|w_i(t,x)| ≤ 3·Wn/Wd` at every stage `t ≤ 2^p`.** -/
theorem unit_weight_rows (W a : PTm 2) (Kp : PTm 1) (N t x R p Wn Wd : PTm n)
    (hR : Γ ⊢[PRAAx] le one R) (hWd : Γ ⊢[PRAAx] le one Wd)
    (hK : Γ ⊢[PRAAx] inst1 Kp x ≐ anchorDegree R p) (ht : Γ ⊢[PRAAx] le t (pw two p))
    (rowsW : Γ ⊢[PRAAx] summandsBounded W N x Wn Wd)
    (rowsA : Γ ⊢[PRAAx] summandsBounded a N x R one)
    (imagA : Γ ⊢[PRAAx] imaginaryTerms a N x) :
    Γ ⊢[PRAAx] summandsBounded (verticalWeight W a Kp) N (pairT t x) (Wn*num 3) Wd := by
  unfold summandsBounded
  ipra_enter [hi] with [hR, hWd, hK, ht, rowsW, rowsA, imagA] using [subst_summandsBounded, subst_pairT,
    subst_imaginaryTerms, subst_anchorDegree, LeanProofs.IPRA.PTm.subst_num]
  exact unit_weight_node W a Kp (var 0) _ _ _ _ _ _ hR hWd hK ht
    (summand_bound_at W _ _ _ _ (var 0) rowsW hi) (summand_bound_at a _ _ _ _ (var 0) rowsA hi)
    (imaginary_term_at a _ _ (var 0) imagA hi)

#print axioms lift_imaginary
#print axioms sharp_weight_rows
#print axioms unit_weight_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalDominationRows
