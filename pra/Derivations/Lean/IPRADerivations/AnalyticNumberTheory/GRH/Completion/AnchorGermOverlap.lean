import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AnchorGermTable
import IPRADerivations.Analysis.Exponential.FiniteSeries.Products.GaussianScalarExponentialProductTail
import IPRADerivations.Analysis.Polynomials.Coefficients.GaussianRationalCoefficientScaling

/-!
# The change of centre of the anchor germ: the addition law with errors

In the chart of the stage `t` the anchor factor is `A^{σ_t}·exp(κ z)`; the next centre is the point
`z = 1/2` of this chart, and `σ_{t+1} = σ_t - u/(2v)`. With the constants `A^{σ_t}` taken out, the
normalized germ `exp(κ z)` is the same at every stage, and the change of centre reads

  `exp(κ(1/2 + w)) = exp(κ/2)·exp(κ w)`,   `exp(κ/2) = A^{σ_{t+1} - σ_t}`:

the germ of the stage `t+1` times the constant `A^{σ_{t+1} - σ_t}` is the germ of the stage `t`
translated by `1/2`. Here the constant is the rational `λ = stepConstant κ K = ∑_{j ≤ K} (κ/2)^j/j!`
and the stage-`(t+1)` germ times `λ` is the coefficientwise scaled table `scaledGerm κ K`.

Proved here, as object derivations for free terms:

* `scaled_evaluation`, `scaled_length`, `scaled_canonical`: `scaledGerm κ K (z) = λ·anchorGerm κ K (z)`,
  length `K+1`, canonical coefficients in the format of the continuation;
* `scaled_disk_cap`: with `|κ/2| ≤ R` and the cap hypotheses of `AnchorGermTable.anchor_disk_cap`,
  the scaled germ is at most `3^R·3^R`;
* `anchor_overlap` (**the addition law with errors**): if `1 ≤ R`, `|κ| ≤ R` and the degree is
  `K = anchorDegree R p` (the rectangular cutoff `16·(2R² + 2R + p + 40)` of
  `GaussianScalarExponentialProductTail`), then

    `chartOverlap (scaledGerm κ K) (anchorGerm κ K) p`,

  i.e. `|λ·G(v/8) - G((4+v)/8)| ≤ 2^-p` for `|v| ≤ 1`. The error comes from
  `GaussianScalarExponentialProductTail.actual_scalar_product_dyadic`
  (`|E_K(a)E_K(b) - E_K(a+b)| ≤ 2^-p` for `|a|, |b| ≤ R`) at `a = κ/2`, `b = κv/8`, with the exact
  identity `κ·(4+v)/8 = κ/2 + κ·v/8`.

Not proved here: no mathematical input is assumed; `1 ≤ R`, the bound `|κ| ≤ R` and the cap
hypotheses are named arguments. The degree is the computed cutoff `anchorDegree R p`; a germ of
another degree is compared with it by `AnchorGermTable.anchor_truncation`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorGermOverlap

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianBalancedRadiusSyntax (coefficient)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalCoefficientScaling (scaled subst_scaled scaled_length scaled_entry_canonical
  evaluation_linearity qmul_add)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalHorner (evaluate qadd qmul positive_product subst_qmul)
open GaussianRationalMetric (bounded distanceBounded subst_bounded)
open GaussianRationalPolynomialExponential (scalarBody scalarSum subst_scalarSum)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qmul_congr)
open FinitePolePilotChain (diskCap disk_cap_at subst_diskCap)
open FinitePolePilotTransfer (chartOverlap subst_chartOverlap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients subst_canonicalCoefficients)
open LogDerivGermOverlap (point_identity new_point_bound two_positive)
open AnchorGermTable (anchorGerm subst_anchorGerm anchor_length anchor_evaluation anchor_disk_cap exponential_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The scaled germ -/

/-- The degree `16·(2R² + 2R + p + 40)` at which the addition law holds with error `2^-p`. -/
def anchorDegree (R p : PTm n) : PTm n := GaussianScalarExponentialProductTail.rectangleCutoff R p
ipra_subst anchorDegree [GaussianScalarExponentialProductTail.rectangleCutoff,
  GaussianScalarExponentialProductTail.reserve,GaussianScalarExponentialProductTail.growthExponent]

/-- The constant `λ = ∑_{j ≤ K} (κ/2)^j/j!`, the rational value of `exp(κ/2) = A^{σ_{t+1} - σ_t}`. -/
def stepConstant (κ K : PTm n) : PTm n := scalarSum (qmul κ LogDerivGermOverlap.half) K
ipra_subst stepConstant [subst_scalarSum,subst_qmul,LogDerivGermOverlap.subst_half]

/-- The germ of the stage `t+1` times the constant `λ`. -/
def scaledGerm (κ K : PTm n) : PTm n := scaled (anchorGerm κ K) (stepConstant κ K)
ipra_subst scaledGerm [subst_scaled,subst_anchorGerm,subst_stepConstant]

theorem scaled_evaluation (κ K z : PTm n) :
    Γ ⊢[PRAAx] evaluate (scaledGerm κ K) z ≐ qmul (stepConstant κ K) (scalarSum (qmul κ z) K) :=
  (evaluation_linearity _ _ _).eqTrans (qmul_congr (.eqRefl _) (anchor_evaluation κ K z))

theorem scaled_germ_length (κ K : PTm n) : Γ ⊢[PRAAx] length (scaledGerm κ K) ≐ succ K :=
  (scaled_length _ _).eqTrans (anchor_length κ K)

private theorem scaled_entry (κ K j : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalHorner.canonical (coefficient (scaledGerm κ K) K j) :=
  scaled_entry_canonical _ _ _
    (lt_congr (.eqRefl _) (anchor_length κ K).eqSymm (Common.lt_succ_of_le (Common.monus_le_self K j)))

theorem scaled_canonical (κ K J : PTm n) : Γ ⊢[PRAAx] canonicalCoefficients (scaledGerm κ K) K J := by
  unfold canonicalCoefficients
  ipra_enter [_hj] using [subst_scaledGerm]
  exact scaled_entry _ _ (var 0)

private theorem scaled_cap_point (κ K ρ S U V R z : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V)
    (hκ : Γ ⊢[PRAAx] bounded κ U V) (reach : Γ ⊢[PRAAx] le (U*ρ) (R*(V*S)))
    (hhalf : Γ ⊢[PRAAx] bounded (qmul κ LogDerivGermOverlap.half) R one) (hz : Γ ⊢[PRAAx] bounded z ρ S) :
    Γ ⊢[PRAAx] bounded (evaluate (scaledGerm κ K) z) (pw (num 3) R*pw (num 3) R) (one*one) :=
  bound_congr (evaluation_linearity _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ (le_refl one) (le_refl one) (exponential_cap _ R K hhalf)
      (disk_cap_at _ _ _ _ _ _ (anchor_disk_cap κ K ρ S U V R hS hV hκ reach) hz))

/-- **Cap of the scaled germ.** -/
theorem scaled_disk_cap (κ K ρ S U V R : PTm n) (hS : Γ ⊢[PRAAx] le one S) (hV : Γ ⊢[PRAAx] le one V)
    (hκ : Γ ⊢[PRAAx] bounded κ U V) (reach : Γ ⊢[PRAAx] le (U*ρ) (R*(V*S)))
    (hhalf : Γ ⊢[PRAAx] bounded (qmul κ LogDerivGermOverlap.half) R one) :
    Γ ⊢[PRAAx] diskCap (scaledGerm κ K) ρ S (pw (num 3) R*pw (num 3) R) (one*one) := by
  unfold diskCap
  ipra_enter [hz] with [hS,hV,hκ,reach,hhalf] using [subst_scaledGerm,subst_bounded,subst_qmul,LogDerivGermOverlap.subst_half]
  exact scaled_cap_point _ _ _ _ _ _ _ (var 0) hS hV hκ reach hhalf hz

/-! ### The addition law -/

/-- `κ·((4+v)/8) = κ/2 + κ·(v/8)`. -/
theorem rate_point (κ v : PTm n) :
    Γ ⊢[PRAAx] qmul κ (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)) ≐
      qadd (qmul κ LogDerivGermOverlap.half) (qmul κ (qmul (radiusPoint one (num 8)) v)) :=
  (qmul_congr (.eqRefl κ) (point_identity v).eqSymm).eqTrans (qmul_add _ _ _)

theorem half_rate_bound (κ R : PTm n) (hκ : Γ ⊢[PRAAx] bounded κ R one) :
    Γ ⊢[PRAAx] bounded (qmul κ LogDerivGermOverlap.half) R one :=
  bounded_radius_mono _ _ _ _ _ (positive_product _ _ (le_refl one) two_positive) (le_refl one)
    (le_of_eq_add (d := R) (by ipra_ring))
    (bounded_product κ LogDerivGermOverlap.half R one one two (le_refl one) two_positive hκ (radius_bounded one two two_positive))

private theorem overlap_point (κ R p v : PTm n) (hR : Γ ⊢[PRAAx] le one R) (hκ : Γ ⊢[PRAAx] bounded κ R one)
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded (evaluate (scaledGerm κ (anchorDegree R p)) (qmul (radiusPoint one (num 8)) v))
      (evaluate (anchorGerm κ (anchorDegree R p)) (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v)))
      one (unit p) := by
  let a := qmul (radiusPoint one (num 8)) v
  have h16 : Γ ⊢[PRAAx] le one (num 16 : PTm n) := le_of_eq_add (d := num 15) (by ipra_ring)
  have hw : Γ ⊢[PRAAx] bounded (qmul κ a) R one :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ (le_refl one) h16) (le_refl one)
      (le_of_eq_add (d := R*num 6) (by ipra_ring))
      (bounded_product κ a R one (num 10) (num 16) (le_refl one) h16 hκ (new_point_bound v hv))
  have prod := GaussianScalarExponentialProductTail.actual_scalar_product_dyadic (qmul κ LogDerivGermOverlap.half) (qmul κ a) R p hR
    (half_rate_bound κ R hκ) hw
  have old : Γ ⊢[PRAAx] evaluate (anchorGerm κ (anchorDegree R p)) (qmul (radiusPoint one (num 8))
      (qadd (radiusPoint (num 8) two) v)) ≐ scalarSum (qadd (qmul κ LogDerivGermOverlap.half) (qmul κ a)) (anchorDegree R p) :=
    (anchor_evaluation _ _ _).eqTrans (GaussianRationalFiniteSum.sum_index_congr scalarBody (.eqRefl _) (rate_point κ v))
  exact distance_congr (scaled_evaluation κ _ a).eqSymm old.eqSymm (.eqRefl _) (.eqRefl _) prod

/-- **The addition law with errors.** For `1 ≤ R`, `|κ| ≤ R` and the degree `K = anchorDegree R p`,
the germ times `λ = E_K(κ/2)` in the next chart and the germ in the current chart satisfy the
change of centre of the continuation with error `2^-p`. -/
theorem anchor_overlap (κ R p : PTm n) (hR : Γ ⊢[PRAAx] le one R) (hκ : Γ ⊢[PRAAx] bounded κ R one) :
    Γ ⊢[PRAAx] chartOverlap (scaledGerm κ (anchorDegree R p)) (anchorGerm κ (anchorDegree R p)) p := by
  unfold chartOverlap
  ipra_enter [hv] with [hR,hκ] using [subst_scaledGerm,subst_anchorGerm,subst_anchorDegree,subst_bounded,subst_unit]
  exact overlap_point _ _ _ (var 0) hR hκ hv

#print axioms scaled_evaluation
#print axioms scaled_canonical
#print axioms scaled_disk_cap
#print axioms anchor_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.AnchorGermOverlap
