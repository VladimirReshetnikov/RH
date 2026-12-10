import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorGermOverlap
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# The truncated exponential at Gaussian rational arguments: one node of a change of centre

`E_J(z) = Σ_{k<J} z^k/k!` is `GaussianRationalExponentialTail.scalarPrefix z J`, and
`GaussianRationalPolynomialExponential.scalarSum z K = E_{K+1}(z)` (the two are the same term,
`sum scalarBody (K+1) z`). Everything here is for arbitrary Gaussian rationals: no argument is
assumed real or nonnegative.

What the tree already has for complex arguments (nothing is re-proved):

* the addition law with error, `GaussianScalarExponentialProductTail.actual_scalar_product_dyadic`:
  for `1 ≤ R`, `|u| ≤ R`, `|v| ≤ R` and `K = rectangleCutoff R p = 16·(2R² + 2R + p + 40)`,
  `|E_{K+1}(u)·E_{K+1}(v) − E_{K+1}(u + v)| ≤ 2^-p`;
* the cap `|E_{K+1}(z)| ≤ 3^R` for `|z| ≤ R` at every cutoff
  (`GaussianPositiveExponentialMajorant.disk_bound`, `AnchorGermTable.exponential_cap`);
* for one exponential `exp(κζ)` the change of centre `AnchorGermOverlap.anchor_overlap`.

Proved here, in the node form of a quadrature (`FinitePolePilotTail.node_at`: the node `i` of
`buffer w a d N y` at the chart point `ζ` is `w_i·E_{d+1}(ζ·a_i)`), with `K = rectangleCutoff R p`:

* `argument_point`: `((4+v)/8)·a = a/2 + (v/8)·a`;
* `node_addition`: for `1 ≤ R`, `|a| ≤ R`, `|v| ≤ 1`:
  `|E_{K+1}(a/2)·E_{K+1}((v/8)·a) − E_{K+1}(((4+v)/8)·a)| ≤ 2^-p`;
* `weighted_distance`: `|t| ≤ Wn/Wd` and `|u − v| ≤ A/B` give `|t·u − t·v| ≤ Wn·A/(Wd·B)`;
* `node_step`: for a weight `|w| ≤ Wn/Wd`:
  `|(w·E_{K+1}(a/2))·E_{K+1}((v/8)·a) − w·E_{K+1}(((4+v)/8)·a)| ≤ Wn/(Wd·2^p)`:
  the node with the weight `w·E_{K+1}(a/2)` in the chart about the next centre against the node
  with the weight `w` in the current chart;
* `prefix_cap`, `step_factor_cap`: `|E_{K+1}(z)| ≤ 3^R` for `|z| ≤ R`, and `|E_{K+1}(a/2)| ≤ 3^R`
  for `|a| ≤ R`.

Not proved here: nothing is assumed. The cap `3^R` is the crude one; for a purely imaginary
argument the sharp statement `|E_{K+1}(iθ)|² ≤ 1 + 2^-p` is not derived in this module.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalWindowExponential

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalExponentialTail (scalarPrefix)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (bounded distanceBounded qsub)
open GaussianRationalPolynomialExponential (scalarBody scalarSum)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalRoundedPower (multiplication_difference)
open GaussianRationalSyntheticDivision (qmul_congr qadd_congr)
open GaussianReciprocalHorner (qmul_associative)
open GaussianScalarExponentialProductTail (rectangleCutoff actual_scalar_product_dyadic)
open LogDerivGermOverlap (new_point_bound)
open AnchorGermOverlap (rate_point half_rate_bound)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The chart points in the argument of a node -/

/-- `((4+v)/8)·a = a/2 + (v/8)·a`. -/
theorem argument_point (a v : PTm n) :
    Γ ⊢[PRAAx] qmul (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)) a ≐
      qadd (qmul a LogDerivGermOverlap.half) (qmul (qmul (radiusPoint one (num 8)) v) a) :=
  (qmul_commutative _ a).eqTrans
    ((rate_point a v).eqTrans (qadd_congr (.eqRefl _) (qmul_commutative a _)))

private theorem sixteen_positive : Γ ⊢[PRAAx] le one (num 16 : PTm n) := by ipra_pos

/-- `|(v/8)·a| ≤ R` for `|a| ≤ R`, `|v| ≤ 1`. -/
theorem new_argument_bound (a R v : PTm n) (ha : Γ ⊢[PRAAx] bounded a R one)
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] bounded (qmul (qmul (radiusPoint one (num 8)) v) a) R one :=
  bounded_radius_mono _ _ _ _ _ (positive_product _ _ sixteen_positive (le_refl one)) (le_refl one)
    (by ipra_le!)
    (bounded_product _ a (num 10) (num 16) R one sixteen_positive (le_refl one) (new_point_bound v hv) ha)

/-! ### The addition law at one node -/

/-- **The addition law at the chart points of one node.** For `1 ≤ R`, `|a| ≤ R`, `|v| ≤ 1` and
`K = rectangleCutoff R p`: `|E_{K+1}(a/2)·E_{K+1}((v/8)·a) − E_{K+1}(((4+v)/8)·a)| ≤ 2^-p`. -/
theorem node_addition (a R p v : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (ha : Γ ⊢[PRAAx] bounded a R one) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (scalarSum (qmul a LogDerivGermOverlap.half) (rectangleCutoff R p))
        (scalarSum (qmul (qmul (radiusPoint one (num 8)) v) a) (rectangleCutoff R p)))
      (scalarSum (qmul (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)) a)
        (rectangleCutoff R p))
      one (unit p) :=
  distance_congr (.eqRefl _)
    (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl _) (argument_point a v).eqSymm)
    (.eqRefl _) (.eqRefl _)
    (actual_scalar_product_dyadic _ _ R p hR (half_rate_bound a R ha) (new_argument_bound a R v ha hv))

/-- `|t| ≤ Wn/Wd` and `|u − v| ≤ A/B` give `|t·u − t·v| ≤ Wn·A/(Wd·B)`. -/
theorem weighted_distance (t u v Wn Wd A B : PTm n) (hWd : Γ ⊢[PRAAx] le one Wd)
    (hB : Γ ⊢[PRAAx] le one B) (ht : Γ ⊢[PRAAx] bounded t Wn Wd)
    (hd : Γ ⊢[PRAAx] distanceBounded u v A B) :
    Γ ⊢[PRAAx] distanceBounded (qmul t u) (qmul t v) (Wn*A) (Wd*B) :=
  bound_congr (multiplication_difference t u v).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product t (qsub u v) Wn Wd A B hWd hB ht hd)

/-- **One node of the change of centre.** The node with the weight `w·E_{K+1}(a/2)` in the chart
about the next centre against the node with the weight `w` in the current chart, for
`K = rectangleCutoff R p`, `|a| ≤ R`, `|w| ≤ Wn/Wd`: the error is `Wn/(Wd·2^p)`. -/
theorem node_step (w a R p v Wn Wd : PTm n) (hR : Γ ⊢[PRAAx] le one R)
    (hWd : Γ ⊢[PRAAx] le one Wd) (hw : Γ ⊢[PRAAx] bounded w Wn Wd)
    (ha : Γ ⊢[PRAAx] bounded a R one) (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (qmul (qmul w (scalarSum (qmul a LogDerivGermOverlap.half) (rectangleCutoff R p)))
        (scalarPrefix (qmul (qmul (radiusPoint one (num 8)) v) a) (succ (rectangleCutoff R p))))
      (qmul w (scalarPrefix (qmul (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)) a)
        (succ (rectangleCutoff R p))))
      Wn (Wd*unit p) :=
  distance_congr (qmul_associative _ _ _).eqSymm (.eqRefl _) (Common.mul_one_right Wn) (.eqRefl _)
    (weighted_distance w _ _ Wn Wd one (unit p) hWd (unit_positive p) hw (node_addition a R p v hR ha hv))

/-! ### Caps -/

/-- `|E_{K+1}(z)| ≤ 3^R` for `|z| ≤ R`, at every cutoff. -/
theorem prefix_cap (z R K : PTm n) (hz : Γ ⊢[PRAAx] bounded z R one) :
    Γ ⊢[PRAAx] bounded (scalarPrefix z (succ K)) (pw (num 3) R) one :=
  GaussianPositiveExponentialMajorant.disk_bound z R K hz

/-- `|E_{K+1}(a/2)| ≤ 3^R` for `|a| ≤ R`: the crude cap of the factor of one step. -/
theorem step_factor_cap (a R K : PTm n) (ha : Γ ⊢[PRAAx] bounded a R one) :
    Γ ⊢[PRAAx] bounded (scalarSum (qmul a LogDerivGermOverlap.half) K) (pw (num 3) R) one :=
  GaussianPositiveExponentialMajorant.disk_bound _ R K (half_rate_bound a R ha)

#print axioms node_addition
#print axioms node_step

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.VerticalWindowExponential
