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
open GaussianDominantPairAlgebra (radiusPoint radius_bounded radius_multiply radius_congr)
open GaussianEulerDecayFactorBounds (fraction_is_radius_point)
open GaussianEulerIntegrandName (coefficient)
open GaussianEulerPowerIncrement (point increment)
open GaussianGammaEulerHeadShift (shifted)
open GaussianNamedDifferenceQuotient (separated inverse inverse_bound actual_inverse)
open GaussianPositiveRationalLogarithm (fraction sample)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono distance_radius_scale distance_triangle_same)
open GaussianRationalHorner (qadd qmul qmul_canonical positive_product)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one bounded_difference_one)
open GaussianRationalRoundedPower (distance_mul_left distance_mul_left_one multiplication_difference)
open GaussianRationalSyntheticDivision (qone qadd_congr qmul_congr)
open GaussianReciprocalHorner (qmul_associative qadd_commutative)
open PrimeRemainderMellinPowerCell (panel value primitive_cell power_shift_diagonal)
open ClosedFormsLogSum (logPrimitive)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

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
  have sq := sq_le_sq hab
  ipra_le (𝔞 V*𝔞 V*𝔞 V)*sl sq

/-- `X/(a·U) ≤ X·b·V/(b²·U·V)` for `b ≤ a`, cleared. -/
theorem shift_radius (X a b U V : PTm n) (hab : Γ ⊢[PRAAx] le b a) :
    Γ ⊢[PRAAx] le (X*((b*b)*(U*V))) ((X*(b*V))*(a*U)) := by
  ipra_le (𝔞 X*𝔞 b*𝔞 V*𝔞 U)*sl hab

/-- `(V + 2b² + bV)·b + b²V` over `b³V` is `(V + 2b² + bV)` over `b²V`. -/
theorem increment_radius (b V : PTm n) :
    Γ ⊢[PRAAx] le (((V+two*(b*b))*b+one*((b*b)*V))*((b*b)*V)) (((V+two*(b*b))+b*V)*(((b*b)*V)*b)) :=
  le_of_eq_add (d := zero) (by ipra_ring)

/-- `M·(V + 2b² + bV)/(b³V) ≤ M·(2V + 2b)·U/(b²·U·V)` for `1 ≤ b`, cleared. -/
theorem panel_radius (M b U V : PTm n) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] le (((one*M)*((V+two*(b*b))+b*V))*((b*b)*(U*V)))
      (((M*(two*V+two*b))*U)*((b*one)*((b*b)*V))) := by
  ipra_le (𝔞 M*𝔞 U*𝔞 V*𝔞 V*𝔞 b*𝔞 b)*sl hb

/-! ### Exact identities -/

private theorem pull_left (x y c : PTm n) : Γ ⊢[PRAAx] qmul x (qmul y c) ≐ qmul y (qmul x c) :=
  (qmul_associative x y c).eqSymm.eqTrans
    ((qmul_congr (qmul_commutative x y) (.eqRefl _)).eqTrans (qmul_associative y x c))

/-- `I·c = 1`: the certified inverse of `Z/B` against the exponent of the primitive. -/
theorem inverse_cancel (Z B : PTm n) (sep : Γ ⊢[PRAAx] separated Z B) :
    Γ ⊢[PRAAx] qmul (inverse Z B) (coefficient (shifted Z B) B) ≐ qone :=
  (qmul_congr (.eqRefl _)
    ((GaussianEulerIntegrationByPartsParameterShift.shifted_coefficient Z B sep.andE₁).eqTrans
      ((qadd_commutative _ _).eqTrans
        (GaussianRationalLinearProduct.add_sub_right qone (GaussianRationalHorner.ofGaussian Z B)
          (GaussianRationalHorner.ofGaussian_canonical _ _ sep.andE₁))))).eqTrans
    (actual_inverse Z B sep)

/-- `A(y') − A(y) = I·(L' − L)`. -/
theorem shape_difference (I L L' : PTm n) :
    Γ ⊢[PRAAx] qsub (qsub (qmul I L') (qmul I I)) (qsub (qmul I L) (qmul I I)) ≐ qmul I (qsub L' L) :=
  (GaussianNameArithmetic.sum_difference_cancel_right (qmul I L') (qmul I L) (qnegative (qmul I I))).eqTrans
    (multiplication_difference I L' L)

/-- `(c·f)·(I·L' − I·I) = f·L' − f·I` when `I·c = 1`. -/
theorem value_shape (c f I L' : PTm n) (hcI : Γ ⊢[PRAAx] qmul I c ≐ qone) :
    Γ ⊢[PRAAx] qmul (qmul c f) (qsub (qmul I L') (qmul I I)) ≐ qsub (qmul f L') (qmul f I) := by
  have s1 : Γ ⊢[PRAAx] qmul (qmul c f) (qsub (qmul I L') (qmul I I)) ≐
      qmul (qmul c f) (qmul I (qsub L' I)) :=
    qmul_congr (.eqRefl _) (multiplication_difference I L' I)
  have s2 : Γ ⊢[PRAAx] qmul (qmul c f) (qmul I (qsub L' I)) ≐ qmul (qmul I c) (qmul f (qsub L' I)) :=
    (qmul_associative c f (qmul I (qsub L' I))).eqTrans
      ((qmul_congr (.eqRefl c) (pull_left f I (qsub L' I))).eqTrans
        ((qmul_associative c I (qmul f (qsub L' I))).eqSymm.eqTrans
          (qmul_congr (qmul_commutative c I) (.eqRefl _))))
  have s3 : Γ ⊢[PRAAx] qmul (qmul I c) (qmul f (qsub L' I)) ≐ qmul f (qsub L' I) :=
    (qmul_congr hcI (.eqRefl _)).eqTrans
      ((qmul_commutative qone (qmul f (qsub L' I))).eqTrans
        (GaussianReciprocalHorner.qmul_one_right _ (qmul_canonical _ _)))
  exact s1.eqTrans (s2.eqTrans (s3.eqTrans (multiplication_difference f L' I).eqSymm))

/-- `(f·X − f·I) + I·f = f·X`. -/
theorem shape_close (f I X : PTm n) :
    Γ ⊢[PRAAx] qadd (qsub (qmul f X) (qmul f I)) (qmul I f) ≐ qmul f X :=
  (qadd_congr (.eqRefl _) (qmul_commutative I f)).eqTrans
    ((qadd_commutative _ _).eqTrans
      (GaussianRationalLinearProduct.add_sub_right (qmul f I) (qmul f X) (qmul_canonical _ _)))

/-- `(1/a)·((a/b)·w) = (1/b)·w`. -/
theorem fraction_cancel (a b w : PTm n) (ha : Γ ⊢[PRAAx] le one a) (hb : Γ ⊢[PRAAx] le one b) :
    Γ ⊢[PRAAx] qmul (fraction one a) (qmul (fraction a b) w) ≐ qmul (radiusPoint one b) w := by
  have cancel : Γ ⊢[PRAAx] qmul (fraction one a) (fraction a b) ≐ radiusPoint one b :=
    (qmul_congr (fraction_is_radius_point one a ha) (fraction_is_radius_point a b hb)).eqTrans
      ((radius_multiply one a a b ha hb).eqTrans
        ((radius_congr (.eqRefl _) (mul_comm a b)).eqTrans
          (GaussianEulerWeightedHalfDecay.radius_rescale one b a hb ha)))
  exact (qmul_associative _ _ w).eqSymm.eqTrans (qmul_congr cancel (.eqRefl _))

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
  let I := inverse Z B
  let P := point p (shifted Z B) B a b
  let P' := point p (shifted Z B) B (a+one) b
  let L := sample t a b
  let L' := sample t (a+one) b
  let A := qsub (qmul I L) (qmul I I)
  let A' := qsub (qmul I L') (qmul I I)
  let w := point p Z B a b
  let f := panel p Z B a b
  let r := fraction one a
  -- positivity and the two compact domains
  have ha : Γ ⊢[PRAAx] le one a := le_trans hb hab
  have hU := unit_positive (Γ := Γ) p
  have hV := unit_positive (Γ := Γ) t
  have hbb := positive_product _ _ hb hb
  have hbV : Γ ⊢[PRAAx] le one ((b*b)*unit t) := positive_product _ _ hbb hV
  have hDc := cell_denominator_positive (Γ := Γ) p t b hb
  have hT : Γ ⊢[PRAAx] le a (T*b) := le_trans (le_add_right a one) ht
  have ha1 : Γ ⊢[PRAAx] le one (a+one) := le_trans ha (le_add_right a one)
  have domA : Γ ⊢[PRAAx] GaussianCompactLogarithmBounds.domain a b one T :=
    .andI (.andI ha hb) (.andI (le_congr (.eqRefl _) (one_mul a).eqSymm hab) hT)
  have domA' : Γ ⊢[PRAAx] GaussianCompactLogarithmBounds.domain (a+one) b one T :=
    .andI (.andI ha1 hb)
      (.andI (le_congr (.eqRefl _) (one_mul (a+one)).eqSymm (le_trans hab (le_add_right a one))) ht)
  -- caps
  have bI : Γ ⊢[PRAAx] bounded I B one := inverse_bound Z B sep
  have bL' : Γ ⊢[PRAAx] bounded L' (GaussianCompactLogarithmBounds.radius one T) one :=
    GaussianCompactLogarithmBounds.sample_bound t (a+one) b one T (le_refl one) domA'
  have bA' : Γ ⊢[PRAAx] bounded A' (shapeCap B T) one :=
    bounded_difference_one (bounded_product_one bI bL') (bounded_product_one bI bI)
  have bP : Γ ⊢[PRAAx] bounded P (GaussianEulerCompactPowerMajorant.majorant R one T) one :=
    GaussianEulerCompactPowerMajorant.original_power_observation p (shifted Z B) R B one T a b hc domA
  have bw : Γ ⊢[PRAAx] bounded w (GaussianEulerCompactPowerMajorant.majorant R one T) one :=
    GaussianEulerCompactPowerMajorant.original_power_observation p Z R B one T a b hz domA
  have bf : Γ ⊢[PRAAx] bounded f (one*GaussianEulerCompactPowerMajorant.majorant R one T) (b*one) :=
    bounded_product _ _ _ _ _ _ hb (le_refl one) (radius_bounded one b hb) bw
  have br : Γ ⊢[PRAAx] bounded r one a :=
    bound_congr (fraction_is_radius_point one a ha).eqSymm (.eqRefl _) (.eqRefl _) (radius_bounded one a ha)
  have brb : Γ ⊢[PRAAx] bounded r one b := bounded_radius_mono_den hb hab br
  -- the power cell: `P' − P ≈ c·f`, carried by `A'`
  have cell := primitive_cell p Z R B T a b
    (.andI hc (.andI domA (.andI domA' (le_congr (Common.mul_one_right _).eqSymm (.eqRefl _) small))))
  have hD1 : Γ ⊢[PRAAx] le one (PrimeRemainderMellinPowerCell.denominator p b) := positive_product _ _ hbb hU
  have t1raw := distance_mul_left_one hD1 bA' cell
  have t1 : Γ ⊢[PRAAx] distanceBounded (qmul (qsub P' P) A') (qmul (value p Z B a b) A')
      ((shapeCap B T*PrimeRemainderMellinPowerCell.numerator p R T b)*unit t) (cellDenominator p t b) :=
    distance_congr (qmul_commutative _ _) (qmul_commutative _ _) (.eqRefl _)
      (by dsimp only [PrimeRemainderMellinPowerCell.denominator,cellDenominator]; ipra_ring)
      (distance_radius_scale hD1 hV t1raw)
  -- the log increment: `L' − L ≈ 1/a`, carried by `P·I`
  have inc := GaussianPositiveRationalLogarithmIncrement.original_increment t t a b one ha hb
  have incN : Γ ⊢[PRAAx] distanceBounded (qsub L' L) r (unit t+two*(b*b)) ((b*b)*unit t) :=
    distance_radius_mono _ _ _ _ _ _
      (positive_product _ _ (positive_product _ _ ha ha) (positive_product _ _ hV hV)) hbV
      (log_radius a b (unit t) hab) inc
  have t2raw := distance_mul_left_one hbV bP (distance_mul_left_one hbV bI incN)
  have t2 : Γ ⊢[PRAAx] distanceBounded (qmul P (qmul I (qsub L' L))) (qmul P (qmul I r))
      ((GaussianEulerCompactPowerMajorant.majorant R one T*(B*(unit t+two*(b*b))))*unit p)
      (cellDenominator p t b) :=
    distance_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (by dsimp only [cellDenominator]; ipra_ring)
      (distance_radius_scale hbV hU t2raw)
  -- the exact split of `Φ' − Φ` and the first two errors
  have split : Γ ⊢[PRAAx] qsub (logPrimitive p Z B t (a+one) b) (logPrimitive p Z B t a b) ≐
      qadd (qmul (qsub P' P) A') (qmul P (qmul I (qsub L' L))) :=
    (GaussianRationalPowerDifference.product_difference P' P A' A).eqTrans
      (qadd_congr (.eqRefl _) (qmul_congr (.eqRefl _) (shape_difference I L L')))
  have d12 := GaussianNameArithmetic.sum_distance _ _ _ _ _ _ _ hDc t1 t2
  have first : Γ ⊢[PRAAx] qmul (value p Z B a b) A' ≐ qsub (qmul f L') (qmul f I) :=
    value_shape (coefficient (shifted Z B) B) f I L' (inverse_cancel Z B sep)
  have d12' := distance_congr split.eqSymm (qadd_congr first (.eqRefl (qmul P (qmul I r))))
    (.eqRefl _) (.eqRefl _) d12
  -- the power shift: `P/a ≈ f`, carried by `I`
  have sd := power_shift_diagonal p Z B a b T (.andI sep.andE₁ (.andI ha hb)) hT
  have t3raw := distance_mul_left ha hU br sd
  have t3a := distance_congr (.eqRefl _) (fraction_cancel a b w ha hb) (.eqRefl _) (.eqRefl _) t3raw
  have haU := positive_product _ _ ha hU
  have t3b := distance_mul_left_one haU bI t3a
  have t3 : Γ ⊢[PRAAx] distanceBounded (qmul P (qmul I r)) (qmul I f)
      ((B*(one*(two*(T+one))))*(b*unit t)) (cellDenominator p t b) :=
    distance_congr ((pull_left P I r).eqTrans (qmul_congr (.eqRefl _) (qmul_commutative P r))).eqSymm
      (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_radius_mono _ _ _ _ _ _ haU hDc (shift_radius _ a b (unit p) (unit t) hab) t3b)
  have d3 : Γ ⊢[PRAAx] distanceBounded (qadd (qsub (qmul f L') (qmul f I)) (qmul P (qmul I r)))
      (qadd (qsub (qmul f L') (qmul f I)) (qmul I f)) ((B*(one*(two*(T+one))))*(b*unit t))
      (cellDenominator p t b) :=
    bound_congr (GaussianNameArithmetic.sum_difference_cancel_left (qsub (qmul f L') (qmul f I))
      (qmul P (qmul I r)) (qmul I f)).eqSymm (.eqRefl _) (.eqRefl _) t3
  -- the panel drift: `f·L' ≈ f·L`
  have nd := GaussianReconstructionRoots.norm_from_distance (qsub L' L) r _ _ _ _ hbV hb incN brb
  have dL : Γ ⊢[PRAAx] distanceBounded L' L ((unit t+two*(b*b))+b*unit t) ((b*b)*unit t) :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ hbV hb) hbV (increment_radius b (unit t)) nd
  have hb1 : Γ ⊢[PRAAx] le one (b*one) := positive_product _ _ hb (le_refl one)
  have t4raw := distance_mul_left hb1 hbV bf dL
  have t4 : Γ ⊢[PRAAx] distanceBounded (qmul f L') (qmul f L)
      ((GaussianEulerCompactPowerMajorant.majorant R one T*(two*unit t+two*b))*unit p)
      (cellDenominator p t b) :=
    distance_radius_mono _ _ _ _ _ _ (positive_product _ _ hb1 hbV) hDc
      (panel_radius _ b (unit p) (unit t) hb) t4raw
  -- assemble
  have d123 := distance_triangle_same _ _ _ _ _ _ hDc d12' d3
  have d123' := distance_congr (.eqRefl _) (shape_close f I L') (.eqRefl _) (.eqRefl _) d123
  exact distance_triangle_same _ _ _ _ _ _ hDc d123' t4

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.LogQuadratureCell
