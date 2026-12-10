import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TubeMarksProduct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitLogDerivNodes

/-!
# The root sum of a split at the nodes of a side whose line is at distance `e/F` from every root

`S` is a coefficient table of length `bound + 1` with a successful split (`GaussianTaylorSplitCore`,
stage `t`): leading coefficient `lead = returnedLead S bound t`, root list
`R = returnedRoots S bound t` with `N = length R` entries, exact root product
`P = returnedPolynomial S bound t`. `SplitLogDerivNodes.root_sum_close_of_nodes` needs a margin
`|S(z)| ≥ 1/B` of the TABLE at the nodes. Here the margin is the one of the ROOT PRODUCT, and it
comes from the distance of the nodes to the roots (`TubeMarksProduct.returned_polynomial_margin`):
if `|z − R_i| ≥ e/F` for all `i < N` and `|lead| ≥ a/b`, then `|P(z)| ≥ a·e^N/(b·F^N)`.

* `budgeted_product_margin`: the budgeted form of
  `SplitLogDerivQuotient.split_log_derivative_of_product_margin` (`E/K = 1/2^p`), from a margin
  `|P(z)| ≥ 1/D` of the root product however obtained.
* `tube_log_derivative`: at a point `z` with `|z| ≤ ρ`, `|z − R_i| ≥ e/F` for all `i`,
  `|S'(z)| ≤ M`, for a split that pays its coefficient error on the disk of radius `ρ + 1`
  (`errorNumerator S bound (ρ+1) · 2^p ≤ errorDenominator S bound t`), and for a natural number `D`
  with

      `b·F^N ≤ D·a·e^N`   (`pay`: `1/D` is at most the margin of the root product),
      `2·D ≤ 2^p`          (`small`: the split error is at most half of `1/D`),

  the logarithmic derivative of the table is within `(D + 2·M·D·D)/2^p` of the root sum:
  `|S'(z)/S(z) − Σ_i 1/(z − R_i)| ≤ (D + M·(D·(2·D)))/2^p`
  (`SplitLogDerivQuotient.split_log_derivative_of_product_margin` with `E/K = 1/2^p`).
* `nodesApart m z R e F`: `|z(i) − R_j| ≥ e/F` at every node `z(i)`, `i < m`, for every `j`;
  `slopeData m z C ρ M`: `|z(i)| ≤ ρ` and `|C'(z(i))| ≤ M` at every node.
* `root_sum_close_of_tube`: `SplitLogDerivModel.rootSumClose m z S R (D + M·(D·(2·D))) 2^p` from
  `nodesApart`, `slopeData` and the two budget inequalities.
* `bottom_nodes_apart`, `top_nodes_apart`, `left_nodes_apart`, `right_nodes_apart`: `nodesApart`
  with `e/F = e/S` at the nodes `SplitLogDerivModel.nodeH`, `nodeV` of a side of the rectangle
  `[L/S, 2] × [−U/S, U/S]` on the mesh refined by `A`, from `TubeMarksNodes.offHeightTube`,
  `offLeftTube`, `offRightTube` for the list.

The budget is explicit: with `δ = e/F`, `pay` and `small` together ask for
`2·b/(a·δ^N) ≤ 2^p`; the error of the conclusion is of order `M·(b/(a·δ^N))²/2^p`. The exponent `N`
is the full number of roots of the split (the crude margin of `TubeMarksProduct`).

Not proved here (explicit hypotheses): `length S = bound + 1`, the success tag, the budget of the
split, `1 ≤ D`, `1 ≤ F`, `1 ≤ b`, the lower bound `a/b` of the leading coefficient
(`TubeMarksProduct.returned_lead_lower` gives `a/b = 1/rawDen lead`), the inequalities `pay` and
`small`, the disk and the slope at the nodes (`slopeData`), and the tube statements for the root
list (`offHeightTube`, `offLeftTube` hold for the sides selected by `TubeMarksSearch`;
`offRightTube` is open).
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TubeMarksRootSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono_one)
open GaussianRationalHorner (evaluate positive_product)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianTaylorSplitCore (returnedPolynomial returnedRoots returnedLead subst_returnedRoots
  subst_returnedLead subst_status)
open GaussianTaylorSplitValueError (errorNumerator errorDenominator error_denominator_positive
  buffer_error)
open RetainedTaylorSplitDerivativeError (buffer_derivative_error)
open SplitLogDerivQuotient (split_log_derivative_of_product_margin)
open SplitLogDerivModel (rootSumClose nodeH nodeV)
open SplitLogDerivNodes (subst_errorNumerator subst_errorDenominator)
open TubeMarksNodes (factorsApart offLeftTube offRightTube offHeightTube subst_offLeftTube
  subst_offRightTube subst_offHeightTube left_side_apart right_side_apart bottom_side_apart
  top_side_apart)
open TubeMarksProduct (lower_weaken returned_polynomial_margin)
open scoped Fm

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **A split that pays its coefficient error, from the margin of its root product.** At `|z| ≤ ρ`
with `|P(z)| ≥ 1/D`, `|S'(z)| ≤ M` and `2·D ≤ 2^p`, the logarithmic derivative of the table is
within `(D + M·(D·(2·D)))/2^p` of the root sum of the split. -/
theorem budgeted_product_margin (S bound t z ρ p D M : PTm n)
    (hlen : Γ ⊢[PRAAx] length S ≐ succ bound)
    (hs : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S bound ≐ one)
    (budget : Γ ⊢[PRAAx] le (errorNumerator S bound (succ ρ)*unit p)
      (one*errorDenominator S bound t))
    (hz : Γ ⊢[PRAAx] bounded z ρ one) (hD : Γ ⊢[PRAAx] le one D)
    (margin : Γ ⊢[PRAAx] lower (evaluate (returnedPolynomial S bound t) z) one D)
    (slope : Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate S z) M one)
    (small : Γ ⊢[PRAAx] le (two*D) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (GaussianRationalHornerDerivative.evaluate S z) (evaluate S z))
      (rootSum (returnedRoots S bound t) (length (returnedRoots S bound t)) z)
      (D+M*(D*(two*D))) (unit p) :=
  have hden := error_denominator_positive (Γ := Γ) S bound t
  have hunit := unit_positive (Γ := Γ) p
  distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (split_log_derivative_of_product_margin S bound t z D M one (unit p) hs hD hunit
      (distance_radius_mono _ _ _ _ _ _ hden hunit budget
        (buffer_error S bound t z (succ ρ) hlen hs (Common.one_le_succ ρ)
          (bounded_radius_mono_one (le_succ_self ρ) hz)))
      (distance_radius_mono _ _ _ _ _ _ hden hunit budget
        (buffer_derivative_error S bound t z ρ hlen hs hz))
      margin slope (le_congr (by ipra_ring) (.eqRefl _) small))

/-- **The logarithmic derivative of a table against the root sum of its split, from the distance
of the point to the roots.** -/
theorem tube_log_derivative (S bound t z ρ p D M e F a b : PTm n)
    (hlen : Γ ⊢[PRAAx] length S ≐ succ bound)
    (hs : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S bound ≐ one)
    (budget : Γ ⊢[PRAAx] le (errorNumerator S bound (succ ρ)*unit p)
      (one*errorDenominator S bound t))
    (hz : Γ ⊢[PRAAx] bounded z ρ one) (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F)
    (hb : Γ ⊢[PRAAx] le one b) (hl : Γ ⊢[PRAAx] lower (returnedLead S bound t) a b)
    (apart : Γ ⊢[PRAAx] factorsApart (returnedRoots S bound t) z e F)
    (slope : Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate S z) M one)
    (pay : Γ ⊢[PRAAx] le (b*pw F (length (returnedRoots S bound t)))
      (D*(a*pw e (length (returnedRoots S bound t)))))
    (small : Γ ⊢[PRAAx] le (two*D) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (GaussianRationalHornerDerivative.evaluate S z) (evaluate S z))
      (rootSum (returnedRoots S bound t) (length (returnedRoots S bound t)) z)
      (D+M*(D*(two*D))) (unit p) :=
  budgeted_product_margin S bound t z ρ p D M hlen hs budget hz hD
    (lower_weaken _ _ _ one D (positive_product _ _ hb (pw_one_le hF _)) hD
      (le_congr (by ipra_ring) (by ipra_ring) pay)
      (returned_polynomial_margin S bound t z e F a b hs hF hb hl apart)) slope small

/-! ## The nodes of a side -/

/-- At the nodes `z(i)`, `i < m`: `|z − R_j| ≥ e/F` for every entry of `R`. -/
def nodesApart (m : PTm n) (z : PTm (n+1)) (R e F : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶ factorsApart (Syn.shift R) z (Syn.shift e) (Syn.shift F))

/-- At the nodes `z(i)`, `i < m`: `|z| ≤ ρ` and `|C'(z)| ≤ M`. -/
def slopeData (m : PTm n) (z : PTm (n+1)) (C ρ M : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift m) ⟶
    (bounded z (Syn.shift ρ) one ⋏
      bounded (GaussianRationalHornerDerivative.evaluate (Syn.shift C) z) (Syn.shift M) one))

/-- **The logarithmic derivative of a table against the root sum of its split at the nodes of a
side at distance at least `e/F` from every root of the split.** -/
theorem root_sum_close_of_tube (m : PTm n) (z : PTm (n+1)) (S bound t ρ p D M e F a b : PTm n)
    (hlen : Γ ⊢[PRAAx] length S ≐ succ bound)
    (hs : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S bound ≐ one)
    (budget : Γ ⊢[PRAAx] le (errorNumerator S bound (succ ρ)*unit p)
      (one*errorDenominator S bound t))
    (hD : Γ ⊢[PRAAx] le one D) (hF : Γ ⊢[PRAAx] le one F) (hb : Γ ⊢[PRAAx] le one b)
    (hl : Γ ⊢[PRAAx] lower (returnedLead S bound t) a b)
    (pay : Γ ⊢[PRAAx] le (b*pw F (length (returnedRoots S bound t)))
      (D*(a*pw e (length (returnedRoots S bound t)))))
    (small : Γ ⊢[PRAAx] le (two*D) (unit p))
    (apart : Γ ⊢[PRAAx] nodesApart m z (returnedRoots S bound t) e F)
    (nodes : Γ ⊢[PRAAx] slopeData m z S ρ M) :
    Γ ⊢[PRAAx] rootSumClose m z S (returnedRoots S bound t) (D+M*(D*(two*D))) (unit p) := by
  ipra_enter [hi] with [hlen, hs, budget, hD, hF, hb, hl, pay, small]
  have here := nodes.allOpen.wk.impE hi
  exact tube_log_derivative _ _ _ _ _ _ _ _ _ _ _ _ hlen hs budget here.andE₁ hD hF hb hl
    (by simpa only [Syn.shift, subst_returnedRoots] using apart.allOpen.wk.impE hi)
    here.andE₂ pay small

/-! ## The four sides of the rectangle -/

/-- The nodes of a horizontal side with ordinate index `b = 0` (the bottom side). -/
theorem bottom_nodes_apart (J S U R A a b m e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] b ≐ zero)
    (off : Γ ⊢[PRAAx] offHeightTube S U e R) :
    Γ ⊢[PRAAx] nodesApart m (nodeH J (A*S) (A*U) a b) R e S := by
  ipra_enter [_hi] with [hS, hA, hb, off] using [nodeH]
  exact bottom_side_apart _ _ _ _ _ _ _ _ hS hA hb off

/-- The nodes of a horizontal side with ordinate index `b = 2·A·U` (the top side). -/
theorem top_nodes_apart (J S U R A a b m e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] b ≐ two*(A*U))
    (off : Γ ⊢[PRAAx] offHeightTube S U e R) :
    Γ ⊢[PRAAx] nodesApart m (nodeH J (A*S) (A*U) a b) R e S := by
  ipra_enter [_hi] with [hS, hA, hb, off] using [nodeH]
  exact top_side_apart _ _ _ _ _ _ _ _ hS hA hb off

/-- The nodes of a vertical side with abscissa index `b = A·L` (the left side). -/
theorem left_nodes_apart (J S L U R A a b m e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] b ≐ A*L)
    (off : Γ ⊢[PRAAx] offLeftTube J S L e R) :
    Γ ⊢[PRAAx] nodesApart m (nodeV J (A*S) (A*U) a b) R e S := by
  ipra_enter [_hi] with [hS, hA, hb, off] using [nodeV]
  exact left_side_apart _ _ _ _ _ _ _ _ _ hS hA hb off

/-- The nodes of a vertical side with abscissa index `b = 2·A·S` (the right side `Re = 2`). -/
theorem right_nodes_apart (J S U R A a b m e : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hA : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] b ≐ two*(A*S))
    (off : Γ ⊢[PRAAx] offRightTube J S e R) :
    Γ ⊢[PRAAx] nodesApart m (nodeV J (A*S) (A*U) a b) R e S := by
  ipra_enter [_hi] with [hS, hA, hb, off] using [nodeV]
  exact right_side_apart _ _ _ _ _ _ _ _ hS hA hb off

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TubeMarksRootSum
