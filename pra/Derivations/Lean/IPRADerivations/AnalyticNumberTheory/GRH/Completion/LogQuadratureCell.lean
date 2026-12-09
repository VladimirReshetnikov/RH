import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ClosedFormsLogSum
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Increments.GaussianPositiveRationalLogarithmIncrement

/-!
# One cell of the power-times-log quadrature

Notation of `ClosedFormsLogSum` and `PrimeRemainderMellinPowerCell`: the exponent `Z` with
`c = Z/B` (`coefficient (shifted Z B) B`), its certified inverse `I = inverse Z B = 1/c`, the power
clock `p` and the log clock `t` (`U = 2^p`, `V = 2^t`), the node `y = a/b` and its right neighbour
`y' = (a+1)/b`. Write `P(y) = point(p, Z + B, B, y) ≈ y^c`, `w(y) = point(p, Z, B, y) ≈ y^{c−1}`,
the panel `f = (1/b)·w(y)`, `L = L_t(y)`, `L' = L_t(y')`, and the primitive
`Φ(y) = P(y)·A(y)`, `A(y) = I·L_t(y) − I·I` (`ClosedFormsLogSum.logPrimitive`), so that
`Φ' = y^{c−1}·L` in the limit.

## Result (arbitrary terms, arbitrary context)

`log_primitive_cell`: if `Z/B` is separated from `0` (`separated Z B`), both `Z` and `Z + B` lie in the
compact disk of radius `R·B`, `1 ≤ b ≤ a`, `a + 1 ≤ T·b` and `R + 1 ≤ a`, then

    |Φ(y') − Φ(y) − f·L| ≤ cellNumerator / ((b·b)·(U·V)),

with the explicit numerator

    cellNumerator = shapeCap·numerator(p,R,T,b)·V + M·(B·(V + 2b²))·U + B·2(T+1)·b·V + M·(2V + 2b)·U,

`M = majorant(R, 1, T)` the compact power cap, `shapeCap = B·Λ + B·B` the cap of `A` with
`Λ = radius(1, T) = T + 26` the compact log cap, and `numerator(p,R,T,b) = K·U + C·b²` the curvature
and clock cost of `PrimeRemainderMellinPowerCell.primitive_cell`. With `U, V ≥ b²` the bound is
`O(1/b²)` per cell.

The proof is the exact split `Φ' − Φ = (P' − P)·A' + P·I·(L' − L)` (with `A' − A = I·(L' − L)`):
the power cell `P' − P ≈ c·f` (`primitive_cell`), `c·f·A' = f·L' − f·I` (since `I·c = 1`), the log
increment `L' − L ≈ 1/a` (`original_increment`), `P/a ≈ f` (`power_shift_diagonal`),
`f·L' − f·I + I·f = f·L'`, and `|f·(L' − L)| ≤ M/b·(1/b + 1/b² + 2/V)`.

No hypothesis is left open in this module: every assumption of `log_primitive_cell` is a checkable
guard in its signature.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.LogQuadratureCell

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono bounded_radius_mono_den)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerIntegrandName (coefficient)
open GaussianEulerPowerIncrement (point)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated inverse inverse_bound actual_inverse)
open GaussianPositiveRationalLogarithm (fraction sample)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale distance_triangle_same)
open GaussianRationalHorner (qadd qmul positive_product)
open GaussianRationalMetric (qsub bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one bounded_difference_one)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open PrimeRemainderMellinPowerCell (panel value primitive_cell power_shift_diagonal)
open ClosedFormsLogSum (logPrimitive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The error of one cell -/

/-- The cap `B·Λ + B·B` of `A(y) = I·L(y) − I·I`, from `|I| ≤ B` and `|L| ≤ Λ = radius(1, T)`. -/
def shapeCap (B T : PTm n) : PTm n := B*GaussianCompactLogarithmBounds.radius one T+B*B

/-- The numerator of the error of one cell (power cell, log increment, power shift, panel drift). -/
def cellNumerator (p t R B T b : PTm n) : PTm n :=
  (shapeCap B T*PrimeRemainderMellinPowerCell.numerator p R T b)*unit t+
    (GaussianEulerCompactPowerMajorant.majorant R one T*(B*(unit t+two*(b*b))))*unit p+
    (B*(one*(two*(T+one))))*(b*unit t)+
    (GaussianEulerCompactPowerMajorant.majorant R one T*(two*unit t+two*b))*unit p

/-- The denominator `b²·2^p·2^t` of the error of one cell. -/
def cellDenominator (p t b : PTm n) : PTm n := (b*b)*(unit p*unit t)

ipra_subst shapeCap [GaussianCompactLogarithmBounds.subst_radius]
ipra_subst cellDenominator [GaussianCoefficientNameBounds.subst_unit]
ipra_subst cellNumerator [subst_shapeCap,PrimeRemainderMellinPowerCell.numerator,PrimeRemainderMellinPowerCell.clockCost,
  GaussianEulerPowerIncrement.curvature,GaussianEulerPowerIncrement.productRemainder,
  GaussianEulerPowerExponentialShift.subst_coefficient,GaussianEulerCompactPowerMajorant.majorant,
  GaussianEulerCompactPowerMajorant.exponentRadius,GaussianCompactLogarithmBounds.subst_radius,
  GaussianCoefficientNameBounds.subst_unit]

theorem cell_denominator_positive (p t b : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le one (cellDenominator p t b) :=
  positive_product _ _ (positive_product _ _ hb hb) (positive_product _ _ (unit_positive p) (unit_positive t))

/-! ### Arithmetic of the radii -/

/-- `1/a² + 2/V ≤ 1/b² + 2/V` for `b ≤ a`, cleared. -/
theorem log_radius (a b V : PTm n) (hab : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] le (((one*one)*(V*V)+(V+V)*(a*a))*((b*b)*V)) ((V+two*(b*b))*((a*a)*(V*V))) := by
  ipra_le! with [sq_le_sq hab]

/-- `X/(a·U) ≤ X·b·V/(b²·U·V)` for `b ≤ a`, cleared. -/
theorem shift_radius (X a b U V : PTm n) (hab : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] le (X*((b*b)*(U*V))) ((X*(b*V))*(a*U)) := by
  ipra_le! with [hab]

/-- `(V + 2b² + bV)·b + b²V` over `b³V` is `(V + 2b² + bV)` over `b²V`. -/
theorem increment_radius (b V : PTm n) :
    Γ ⊢[PRAAx] le (((V+two*(b*b))*b+one*((b*b)*V))*((b*b)*V)) (((V+two*(b*b))+b*V)*(((b*b)*V)*b)) := by
  ipra_le!

/-- `M·(V + 2b² + bV)/(b³V) ≤ M·(2V + 2b)·U/(b²·U·V)` for `1 ≤ b`, cleared. -/
theorem panel_radius (M b U V : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (((one*M)*((V+two*(b*b))+b*V))*((b*b)*(U*V)))
      (((M*(two*V+two*b))*U)*((b*one)*((b*b)*V))) := by
  ipra_le! with [hb]

/-! ### Exact identities -/

/-- `I·c = 1`: the certified inverse of `Z/B` against the exponent of the primitive. -/
theorem inverse_cancel (Z B : PTm n) (sep : Γ ⊢[PRAAx] separated Z B) :
    Γ ⊢[PRAAx] qmul (inverse Z B) (coefficient (shifted Z B) B) ≐ qone :=
  (qmul_congr (.eqRefl _)
    ((GaussianEulerIntegrationByPartsParameterShift.shifted_coefficient Z B sep.andE₁).eqTrans
      (by ipra_gauss_eq with [sep.andE₁]))).eqTrans (actual_inverse Z B sep)

/-- `A(y') − A(y) = I·(L' − L)`. -/
theorem shape_difference (I L L' : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub (qmul I L') (qmul I I)) (qsub (qmul I L) (qmul I I)) ≐ qmul I (qsub L' L) := by
  ipra_gauss_eq

/-- `(c·f)·(I·L' − I·I) = f·L' − f·I` when `I·c = 1`. -/
theorem value_shape (c f I L' : PTm n) (hcI : Γ ⊢[PRAAx] qmul I c ≐ qone) :
    Γ ⊢[PRAAx] qmul (qmul c f) (qsub (qmul I L') (qmul I I)) ≐ qsub (qmul f L') (qmul f I) := by
  ipra_gauss_eq with [hcI]

/-- `(f·X − f·I) + I·f = f·X`. -/
theorem shape_close (f I X : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub (qmul f X) (qmul f I)) (qmul I f) ≐ qmul f X := by
  ipra_gauss_eq

/-- `(1/a)·((a/b)·w) = (1/b)·w`. -/
theorem fraction_cancel (a b w : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qmul (fraction one a) (qmul (fraction a b) w) ≐ qmul (radiusPoint one b) w := by
  ipra_gauss_eq with [ha, hb] using [fraction, radiusPoint, radiusNumerator]

/-! ### One cell -/

/-- **The power-times-log rectangle rule on one cell**: the increment of the primitive
`Φ(y) = y^c·(L(y)/c − 1/c²)` over `[a/b, (a+1)/b]` against the left panel `(1/b)·y^{c−1}·L(y)`. -/
theorem log_primitive_cell (p t Z R B T a b : PTm n)
    (sep : Γ ⊢[PRAAx] separated Z B)
    (hz : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source Z R B one)
    (hc : Γ ⊢[PRAAx] GaussianEulerExponentCompactBounds.source (shifted Z B) R B one)
    (hb : Γ ⊢[PRAAx] le one b) (hab : Γ ⊢[PRAAx] le b a)
    (ht : Γ ⊢[PRAAx] le (a+one) (T*b)) (small : Γ ⊢[PRAAx] le (R+one) a) :
    Γ ⊢[PRAAx] distanceBounded (qsub (logPrimitive p Z B t (a+one) b) (logPrimitive p Z B t a b))
      (qmul (panel p Z B a b) (sample t a b)) (cellNumerator p t R B T b) (cellDenominator p t b) := by
  let I := inverse Z B; let P := point p (shifted Z B) B a b; let P' := point p (shifted Z B) B (a+one) b
  let L := sample t a b; let L' := sample t (a+one) b; let A' := qsub (qmul I L') (qmul I I)
  let w := point p Z B a b; let f := panel p Z B a b; let r := fraction one a
  -- positivity and the two compact domains
  have ha : Γ ⊢[PRAAx] le one a := le_trans hb hab
  have hU := unit_positive (Γ := Γ) p
  have hV := unit_positive (Γ := Γ) t
  have hbb := positive_product _ _ hb hb
  have hbV : Γ ⊢[PRAAx] le one ((b*b)*unit t) := positive_product _ _ hbb hV
  have hDc := cell_denominator_positive (Γ := Γ) p t b hb
  have hT : Γ ⊢[PRAAx] le a (T*b) := le_trans (le_add_right a one) ht
  have domA : Γ ⊢[PRAAx] GaussianCompactLogarithmBounds.domain a b one T :=
    .andI (.andI ha hb) (.andI (le_congr (.eqRefl _) (one_mul a).eqSymm hab) hT)
  have domA' : Γ ⊢[PRAAx] GaussianCompactLogarithmBounds.domain (a+one) b one T :=
    .andI (.andI (le_trans ha (le_add_right a one)) hb)
      (.andI (le_congr (.eqRefl _) (one_mul (a+one)).eqSymm (le_trans hab (le_add_right a one))) ht)
  -- caps
  have bI : Γ ⊢[PRAAx] bounded I B one := inverse_bound Z B sep
  have bA' : Γ ⊢[PRAAx] bounded A' (shapeCap B T) one :=
    bounded_difference_one
      (bounded_product_one bI (GaussianCompactLogarithmBounds.sample_bound t (a+one) b one T (le_refl one) domA'))
      (bounded_product_one bI bI)
  have bP : Γ ⊢[PRAAx] bounded P (GaussianEulerCompactPowerMajorant.majorant R one T) one :=
    GaussianEulerCompactPowerMajorant.original_power_observation p (shifted Z B) R B one T a b hc domA
  have bf : Γ ⊢[PRAAx] bounded f (one*GaussianEulerCompactPowerMajorant.majorant R one T) (b*one) :=
    bounded_product _ _ _ _ _ _ hb (le_refl one) (radius_bounded one b hb)
      (GaussianEulerCompactPowerMajorant.original_power_observation p Z R B one T a b hz domA)
  have br : Γ ⊢[PRAAx] bounded r one a :=
    bound_congr (fraction_is_radius_point one a ha).eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded one a ha)
  -- the power cell: `P' − P ≈ c·f`, carried by `A'`
  have hD1 : Γ ⊢[PRAAx] le one (PrimeRemainderMellinPowerCell.denominator p b) := positive_product _ _ hbb hU
  have t1 : Γ ⊢[PRAAx] distanceBounded (qmul (qsub P' P) A') (qmul (value p Z B a b) A')
      ((shapeCap B T*PrimeRemainderMellinPowerCell.numerator p R T b)*unit t) (cellDenominator p t b) :=
    distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _)
      (by dsimp only [PrimeRemainderMellinPowerCell.denominator,cellDenominator]; ipra_ring)
      (distance_radius_scale hD1 hV
        (distance_mul_left_one hD1 bA'
          (primitive_cell p Z R B T a b
            (.andI hc (.andI domA (.andI domA' (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) small)))))))
  -- the log increment: `L' − L ≈ 1/a`, carried by `P·I`
  have incN : Γ ⊢[PRAAx] distanceBounded (qsub L' L) r (unit t+two*(b*b)) ((b*b)*unit t) :=
    distance_radius_mono _ _ _ _ _ _
      (positive_product _ _ (positive_product _ _ ha ha) (positive_product _ _ hV hV)) hbV
      (log_radius a b (unit t) hab)
      (GaussianPositiveRationalLogarithmIncrement.original_increment t t a b one ha hb)
  have t2 : Γ ⊢[PRAAx] distanceBounded (qmul P (qmul I (qsub L' L))) (qmul P (qmul I r))
      ((GaussianEulerCompactPowerMajorant.majorant R one T*(B*(unit t+two*(b*b))))*unit p)
      (cellDenominator p t b) :=
    distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by dsimp only [cellDenominator]; ipra_ring)
      (distance_radius_scale hbV hU (distance_mul_left_one hbV bP (distance_mul_left_one hbV bI incN)))
  -- the exact split of `Φ' − Φ` and the first two errors
  have d12' : Γ ⊢[PRAAx] distanceBounded (qsub (logPrimitive p Z B t (a+one) b) (logPrimitive p Z B t a b))
      (qadd (qsub (qmul f L') (qmul f I)) (qmul P (qmul I r)))
      ((shapeCap B T*PrimeRemainderMellinPowerCell.numerator p R T b)*unit t+
        (GaussianEulerCompactPowerMajorant.majorant R one T*(B*(unit t+two*(b*b))))*unit p)
      (cellDenominator p t b) :=
    distance_congr
      ((GaussianRationalPowerDifference.product_difference P' P A' (qsub (qmul I L) (qmul I I))).eqTrans
        (qadd_congr (.eqRefl _) (qmul_congr (.eqRefl _) (shape_difference I L L')))).eqSymm
      (qadd_congr (value_shape (coefficient (shifted Z B) B) f I L' (inverse_cancel Z B sep))
        (.eqRefl (qmul P (qmul I r))))
      (.eqRefl _) (.eqRefl _) (GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hDc t1 t2)
  -- the power shift: `P/a ≈ f`, carried by `I`
  have haU := positive_product _ _ ha hU
  have t3 : Γ ⊢[PRAAx] distanceBounded (qmul P (qmul I r)) (qmul I f)
      ((B*(one*(two*(T+one))))*(b*unit t)) (cellDenominator p t b) :=
    distance_congr (by ipra_gauss_eq) (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_radius_mono _ _ _ _ _ _ haU hDc (shift_radius _ a b (unit p) (unit t) hab)
        (distance_mul_left_one haU bI
          (distance_congr (.eqRefl _) (fraction_cancel a b w ha hb) (.eqRefl _) (.eqRefl _)
            (distance_mul_left ha hU br (power_shift_diagonal p Z B a b T (.andI sep.andE₁ (.andI ha hb)) hT)))))
  have d3 : Γ ⊢[PRAAx] distanceBounded (qadd (qsub (qmul f L') (qmul f I)) (qmul P (qmul I r)))
      (qadd (qsub (qmul f L') (qmul f I)) (qmul I f)) ((B*(one*(two*(T+one))))*(b*unit t))
      (cellDenominator p t b) :=
    bound_congr (GaussianNameArithmetic.sum_difference_cancel_left (qsub (qmul f L') (qmul f I))
      (qmul P (qmul I r)) (qmul I f)).eqSymm (.eqRefl _) (.eqRefl _) t3
  -- the panel drift: `f·L' ≈ f·L`
  have hb1 : Γ ⊢[PRAAx] le one (b*one) := positive_product _ _ hb (le_refl one)
  have t4 : Γ ⊢[PRAAx] distanceBounded (qmul f L') (qmul f L)
      ((GaussianEulerCompactPowerMajorant.majorant R one T*(two*unit t+two*b))*unit p)
      (cellDenominator p t b) :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hb1 hbV) hDc
      (panel_radius _ b (unit p) (unit t) hb)
      (distance_mul_left hb1 hbV bf
        (bounded_radius_mono _ _ _ _ _ (positive_product _ _ hbV hb) hbV (increment_radius b (unit t))
          (GaussianReconstructionRoots.norm_from_distance (qsub L' L) r _ _ _ _ hbV hb incN
            (bounded_radius_mono_den hb hab br))))
  -- assemble
  exact distance_triangle_same _ _ _ _ _ _ hDc
    (distance_congr (.eqRefl _) (shape_close f I L') (.eqRefl _) (.eqRefl _)
      (distance_triangle_same _ _ _ _ _ _ hDc d12' d3))
    t4

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LogQuadratureCell
