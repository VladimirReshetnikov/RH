import IPRADerivations.AnalyticNumberTheory.GRH.Completion.LandauCompanionTruncation

/-!
# A table bounded on a circle: its cap, its low prefixes and their tails on the smaller disk

For a coefficient table `P` of the degree `D` and a Gaussian rational `t` (the radius of a circle
in the variable of the table), the hypothesis is the format of the finite Cauchy estimate of the
tree,

  `PrimeRemainderCauchyScaledCircle.evaluatedCircle P t A 1`:   `|P(t·z)| ≤ A` for every `|z| = 1`,

a universally quantified formula over the Gaussian rational points of the unit circle (NOT a schema
over mesh points). `PrimeRemainderCauchyScaledCircle.normalized_coefficient_bounds` turns it into
the common cap `A` of the coefficients of the table dilated by `t`, and
`Analysis.GaussianContractiveHornerTail` sums them geometrically. No constant below contains the
degree `D` of the table.

## Results (arbitrary terms, arbitrary context)

For `|w| ≤ p/(p+1)`:

* `circle_inner_cap`: `|P(t·w)| ≤ A·(p+1)`;
* `circle_prefix_tail`: `|P(t·w) − T_d P(t·w)| ≤ A·(p+1)·(p/(p+1))^(d+1)` for `d ≤ D`
  (`T_d P = AnchorGermTruncation.truncatedTable P D d`, the low prefix).

For `|w| ≤ 1/2` (`p = 1`):

* `circle_half_cap`: `|P(t·w)| ≤ 2·A`;
* `circle_half_tail`: `|P(t·w) − T_d P(t·w)| ≤ 2·A/2^(d+1)`;
* `circle_half_close`: `|P(t·w) − T_d P(t·w)| ≤ 2^-e` if `A·2^e ≤ 2^d`;
* `circle_half_prefix_cap`: **`|T_d P(t·w)| ≤ 4·A`**, for every `d ≤ D`: the cap of a short prefix of
  a long table from a bound of the long table on the circle, with no hypothesis on `D` other than
  `d ≤ D`.

Not proved here (named hypotheses): the length of `P`, `d ≤ D`, the bound on the circle, the bound
of `w`, and in `circle_half_close` the payment.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.UniformCapCauchy

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_symmetric
  norm_from_distance_same)
open GaussianRationalHorner (evaluate qmul)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalPolynomialDilation (dilated dilated_length dilation_evaluation)
open PrimeRemainderCauchyScaledCircle (evaluatedCircle normalized_coefficient_bounds)
open AnchorGermTruncation (truncatedTable)
open LandauCompanionTruncation (geometric_payment)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### A general ratio -/

/-- **The cap on the smaller disk**: `|P(t·w)| ≤ A·(p+1)` for `|w| ≤ p/(p+1)`, from `|P(t·z)| ≤ A`
on `|z| = 1`. -/
theorem circle_inner_cap (P D t A w p : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (circle : Γ ⊢[PRAAx] evaluatedCircle P t A one) (hw : Γ ⊢[PRAAx] bounded w p (succ p)) :
    Γ ⊢[PRAAx] bounded (evaluate P (qmul t w)) (A*succ p) one :=
  bound_congr (dilation_evaluation P D t w hP) (.eqRefl _) (.eqRefl _)
    (GaussianContractiveHornerTail.prefix_bound (dilated P D t) w A p (length (dilated P D t))
      (normalized_coefficient_bounds P D t A hP circle) hw (le_refl _))

/-- **The tail of a low prefix on the smaller disk**:
`|P(t·w) − T_d P(t·w)| ≤ A·(p+1)·(p/(p+1))^(d+1)`. -/
theorem circle_prefix_tail (P D d t A w p : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hd : Γ ⊢[PRAAx] le d D) (circle : Γ ⊢[PRAAx] evaluatedCircle P t A one)
    (hw : Γ ⊢[PRAAx] bounded w p (succ p)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P (qmul t w)) (evaluate (truncatedTable P D d) (qmul t w))
      (A*succ p*pw p (succ d)) (pw (succ p) (succ d)) :=
  distance_congr (.eqRefl _)
    (GaussianPolynomialLowPrefix.original_evaluation P D d (qmul t w) hd).eqSymm (.eqRefl _)
    (.eqRefl _)
    (GaussianContractiveHornerTail.finite_tail P D d t w A p hP hd
      (normalized_coefficient_bounds P D t A hP circle) hw)

/-! ### The half radius -/

/-- `|P(t·w)| ≤ 2·A` for `|w| ≤ 1/2`. -/
theorem circle_half_cap (P D t A w : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (circle : Γ ⊢[PRAAx] evaluatedCircle P t A one) (hw : Γ ⊢[PRAAx] bounded w one two) :
    Γ ⊢[PRAAx] bounded (evaluate P (qmul t w)) (A*succ one) one :=
  circle_inner_cap P D t A w one hP circle hw

/-- `|P(t·w) − T_d P(t·w)| ≤ 2·A/2^(d+1)` for `|w| ≤ 1/2`. -/
theorem circle_half_tail (P D d t A w : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hd : Γ ⊢[PRAAx] le d D) (circle : Γ ⊢[PRAAx] evaluatedCircle P t A one)
    (hw : Γ ⊢[PRAAx] bounded w one two) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P (qmul t w)) (evaluate (truncatedTable P D d) (qmul t w))
      (A*succ one*pw one (succ d)) (pw (succ one) (succ d)) :=
  circle_prefix_tail P D d t A w one hP hd circle hw

/-- **`|P(t·w) − T_d P(t·w)| ≤ 2^-e` for `|w| ≤ 1/2`, if `A·2^e ≤ 2^d`.** -/
theorem circle_half_close (P D d t A e w : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hd : Γ ⊢[PRAAx] le d D) (circle : Γ ⊢[PRAAx] evaluatedCircle P t A one)
    (guard : Γ ⊢[PRAAx] le (A*unit e) (unit d)) (hw : Γ ⊢[PRAAx] bounded w one two) :
    Γ ⊢[PRAAx] distanceBounded (evaluate P (qmul t w)) (evaluate (truncatedTable P D d) (qmul t w))
      one (unit e) :=
  distance_radius_mono _ _ _ _ one (unit e) (unit_positive (succ d)) (unit_positive e)
    (geometric_payment A d e guard) (circle_half_tail P D d t A w hP hd circle hw)

/-- `2·A/2^(d+1) ≤ 2·A`. -/
private theorem tail_whole (A d : PTm n) :
    Γ ⊢[PRAAx] le ((A*succ one*pw one (succ d))*one) ((A*succ one)*pw (succ one) (succ d)) :=
  le_congr
    ((congrMul ((congrMul (.eqRefl (A*succ one))
        (GaussianPolynomialPerturbation.one_power (succ d))).eqTrans
      (Common.mul_one_right (A*succ one))) (.eqRefl one)).eqSymm)
    (.eqRefl _)
    (mul_le_mul_left (A*succ one) (unit_positive (succ d)))

/-- **The cap of a low prefix on the half radius**: `|T_d P(t·w)| ≤ 4·A` for `|w| ≤ 1/2` and every
`d ≤ D`, from `|P(t·z)| ≤ A` on `|z| = 1`. -/
theorem circle_half_prefix_cap (P D d t A w : PTm n) (hP : Γ ⊢[PRAAx] length P ≐ succ D)
    (hd : Γ ⊢[PRAAx] le d D) (circle : Γ ⊢[PRAAx] evaluatedCircle P t A one)
    (hw : Γ ⊢[PRAAx] bounded w one two) :
    Γ ⊢[PRAAx] bounded (evaluate (truncatedTable P D d) (qmul t w)) (A*succ one+A*succ one) one :=
  norm_from_distance_same (le_refl one)
    (distance_symmetric _ _ _ _ (le_refl one)
      (distance_radius_mono _ _ _ _ (A*succ one) one (unit_positive (succ d)) (le_refl one)
        (tail_whole A d) (circle_half_tail P D d t A w hP hd circle hw)))
    (circle_half_cap P D t A w hP circle hw)

#print axioms circle_inner_cap
#print axioms circle_prefix_tail
#print axioms circle_half_close
#print axioms circle_half_prefix_cap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.UniformCapCauchy
