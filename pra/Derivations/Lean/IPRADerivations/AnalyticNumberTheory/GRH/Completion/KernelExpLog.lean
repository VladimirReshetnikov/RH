import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KernelExpWeights
import IPRADerivations.Analysis.Exponential.Estimates.Lipschitz.GaussianRationalUniformExponentialLipschitz
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.GaussianRationalFiniteSumAxis
import IPRADerivations.Analysis.Exponential.Names.Identities.GaussianExponentialAddition

/-!
# The kernel comparison with the harmonic argument from the one with the named logarithm

Notation as in `KernelExpWeights`: at the base datum `x` the node `i` of the base grid `g₀` is
`N_i = b + o + i` over `b = 2^v` (`v` the grid clock), the log clock is `p`, `P = p ∸ v`, the
harmonic horizon is `H`, the mesh factor is `m = 4·2^P`, the shift is `u/v'`. The Taylor argument
of the node is the harmonic one, `a_i = (u/v') · L_i` with `L_i = logPoint(N_i, b, m, H)`; the
named logarithm of `N_i/b` has the rational samples `λ_i = GaussianPositiveRationalLogarithm.sample
P N_i b` (`logSample`), and `|L_i - λ_i| ≤ 8/2^P` when `m (N_i + b) ≤ H`
(`PrimeRemainderDyadicLaplaceLogNode.log_against_name`). Write `κ(J) = sample(q, N_i, b, J, W)`
and `E_K` for the truncated exponential.

Proved here, as object derivations for free terms:

* `relative_of_close`: `|a - w E'| ≤ w/2^(s+1)`, `w ≥ 0`, `E' - E` real and `|E' - E| ≤ 1/2^(s+1)`
  give `|a - w E| ≤ w/2^s` (two-sided, real axis; the sign of `E' - E` is split);
* `exp_axis`: the truncated exponential of a real rational is real;
* `half_close`: `|L - λ| ≤ A/B` gives `|(u/v')L/2 - (u/v')λ/2| ≤ A u/(2 B v')`;
* `shift_of_log`: `shiftComparison` with the half argument `(u/v')L/2` at the order `d+1` and the
  precision `s`, from `shiftComparison` with `(u/v')λ/2` at the precision `s+1`, `|L - λ| ≤ A/B`,
  `|(u/v')L/2| ≤ R`, `L`, `λ` real and the guard `3^(R+1) · A u · 2^(s+1) ≤ B · 2v'`: the two
  half arguments differ by at most `1/(3^(R+1) 2^(s+1))`, both lie in the disk of radius `R+1`, and
  `E_(d+1)` is `3^(R+1)`-Lipschitz there
  (`GaussianRationalUniformExponentialLipschitz.scalar_sum_lipschitz`);
* `window_shift_of_log`: `KernelExpWeights.windowShift g₀ M t (d+1) s x` from `windowLog g₀ M t d s
  x` (the comparison of the representative with the named-log argument `(u/v')λ_i/2` at the order
  `d+1` and the precision `s+1`, at every node `i < M`), `|a_i/2| ≤ R` at every node `i < M`
  (`NodeArgumentsHarmonic.halfBounded (argumentBody g₀) M x R`) and the guard `logGuard g₀ M R s x`:

    `1 ≤ v'`,   `m (N_M + b) ≤ H`,   `3^(R+1) · 8u · 2^(s+1) ≤ 2^P · 2v'`.

Not proved here: the hypothesis `windowLog` (the comparison of the representative with the
argument read on the named logarithm) and the guards. `windowLog` mentions only the representative
`κ`, the samples `λ_i` of the named logarithm of `N_i/b` and the truncation `E_(d+1)`: it is the
functional equation `κ(J) = κ(J+c) (N_i/b)^(c/W)` of the sampled exponential, with
`(N_i/b)^(c/W) = e^((u/v')λ_i/2)` at `c/W = u/(2v')` (up to the sampling error of `λ_i`) and the
truncation error of `E_(d+1)`, relative to `κ(J+c)`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelExpLog

open_ipra
open LeanProofs.IPRA.Analysis
open RationalSupMetric (numeratorOf)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianPositiveExponentialTermBound (actual_positive_fraction)
open GaussianPositiveRealArithmetic (positive sign positive_congr sign_congr positive_add positive_multiply
  positive_inverse_factorial)
open GaussianRationalHorner (qadd qmul canonical represents qadd_represents qmul_represents qadd_canonical
  qmul_canonical canonical_unique represents_congr represents_rescale positive_product)
open GaussianRationalMetric (qsub qnegative bounded distanceBounded qsub_canonical qsub_represents)
open GaussianRationalL1 (rawDen raw_den_positive raw_represents)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr rescale_to)
open GaussianRationalReciprocal (bound_congr bounded_product power subst_power)
open GaussianRationalDistanceOrder (distance_symmetric reversed_difference)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRootAlgebra (equal_of_values re_add im_add re_sub im_sub re_mul im_mul re_scale im_scale)
open GaussianRationalPolynomialExponential (scalarBody scalar_body_at)
open GaussianRationalFiniteSumAxis (rowAxes sum_axis)
open GaussianRationalUniformExponentialLipschitz (scalar_sum_lipschitz)
open GaussianExponentialAddition (unit_near_bound)
open RationalGaussianEmbedding (axis subst_axis axis_add axis_negative axis_multiply axis_congr axis_one)
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeNum nodeDen meshScale argument argumentBody argument_body_at)
open PrimeRemainderDyadicLaplaceLogNode (logPoint log_positive log_against_name)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open ChartRecentringCoefficients (qsub_mul_right)
open KernelNodesTerm (halfPoint)
open KernelNodesIdentity (truncatedExp)
open KernelNodesWeighted (relative relative_congr sign_negative)
open NodeArgumentsSlack (slack_of_bounded half_precision slack_left)
open NodeArgumentsHarmonic (halfBounded)
open KernelExpWeights (shiftComparison stepNumerator stepShift stepDenominator windowShift)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (Q.mk Γ t)

/-! ### A two-sided replacement inside a relative bound -/

theorem slack_right_from (a w E E' e A W X Y Z D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (ha : Γ ⊢[PRAAx] represents a A D) (hw : Γ ⊢[PRAAx] represents w W D)
    (hE : Γ ⊢[PRAAx] represents E X D) (hE' : Γ ⊢[PRAAx] represents E' Y D)
    (he : Γ ⊢[PRAAx] represents e Z D) :
    Γ ⊢[PRAAx] qsub (qadd a (qmul (qadd e e) w)) (qmul w E) ≐
      qadd (qsub (qadd a (qmul e w)) (qmul w E')) (qmul w (qsub e (qsub E E'))) := by
  have hDD := positive_product _ _ hD hD
  have ha2 := represents_rescale a A D D ha
  have lhs := qsub_represents _ _ _ _ _ hDD
    (qadd_represents _ _ _ _ _ hDD ha2
      (qmul_represents _ _ _ _ _ _ hD hD (qadd_represents _ _ _ _ _ hD he he) hw))
    (qmul_represents _ _ _ _ _ _ hD hD hw hE)
  have rhs := qadd_represents _ _ _ _ _ hDD
    (qsub_represents _ _ _ _ _ hDD
      (qadd_represents _ _ _ _ _ hDD ha2 (qmul_represents _ _ _ _ _ _ hD hD he hw))
      (qmul_represents _ _ _ _ _ _ hD hD hw hE'))
    (qmul_represents _ _ _ _ _ _ hD hD hw
      (qsub_represents _ _ _ _ _ hD he (qsub_represents _ _ _ _ _ hD hE hE')))
  apply canonical_unique _ _ _ _ (qsub_canonical _ _) (qadd_canonical _ _) hDD lhs
  apply represents_congr (.eqRefl _) ?_ (.eqRefl _) rhs
  apply equal_of_values <;> simp only [re_add,im_add,re_sub,im_sub,re_mul,im_mul,re_scale,im_scale] <;> ring

private theorem common_den (a w E E' e : PTm n) :
    Γ ⊢[PRAAx] le one (rawDen a*rawDen w*rawDen E*rawDen E'*rawDen e) :=
  positive_product _ _ (positive_product _ _ (positive_product _ _
    (positive_product _ _ (raw_den_positive a) (raw_den_positive w)) (raw_den_positive E))
    (raw_den_positive E')) (raw_den_positive e)

/-- `a + 2e w - wE = (a + e w - wE') + w (e - (E - E'))`. -/
theorem slack_right_close (a w E E' e : PTm n) :
    Γ ⊢[PRAAx] qsub (qadd a (qmul (qadd e e) w)) (qmul w E) ≐
      qadd (qsub (qadd a (qmul e w)) (qmul w E')) (qmul w (qsub e (qsub E E'))) :=
  slack_right_from a w E E' e _ _ _ _ _ _ (common_den a w E E' e)
    (rescale_to a _ _ (rawDen w*rawDen E*rawDen E'*rawDen e) _ (raw_represents a) (by ipra_ring))
    (rescale_to w _ _ (rawDen a*rawDen E*rawDen E'*rawDen e) _ (raw_represents w) (by ipra_ring))
    (rescale_to E _ _ (rawDen a*rawDen w*rawDen E'*rawDen e) _ (raw_represents E) (by ipra_ring))
    (rescale_to E' _ _ (rawDen a*rawDen w*rawDen E*rawDen e) _ (raw_represents E') (by ipra_ring))
    (rescale_to e _ _ (rawDen a*rawDen w*rawDen E*rawDen E') _ (raw_represents e) (by ipra_ring))

/-- `|a - w E'| ≤ w/2^(s+1)`, `w ≥ 0`, `E' - E` real with `|E' - E| ≤ 1/2^(s+1)` give
`|a - w E| ≤ w/2^s` (two-sided, on the real axis). -/
theorem relative_of_close (a w E E' s : PTm n) (hw : Γ ⊢[PRAAx] positive w)
    (row : Γ ⊢[PRAAx] relative a (qmul w E') w (radiusPoint one (unit (succ s))))
    (hax : Γ ⊢[PRAAx] axis (qsub E' E))
    (hb : Γ ⊢[PRAAx] distanceBounded E' E one (unit (succ s))) :
    Γ ⊢[PRAAx] relative a (qmul w E) w (radiusPoint one (unit s)) := by
  let e := radiusPoint one (unit (succ s))
  let X := qsub E' E
  let Y := qsub E E'
  have hU : Γ ⊢[PRAAx] le one (unit (succ s)) := unit_positive _
  have he : Γ ⊢[PRAAx] positive e := actual_positive_fraction one _ hU
  have rX : Γ ⊢[PRAAx] qnegative X ≐ Y := reversed_difference E' E
  have rY : Γ ⊢[PRAAx] qnegative Y ≐ X := reversed_difference E E'
  have hbY : Γ ⊢[PRAAx] distanceBounded E E' one (unit (succ s)) := distance_symmetric E' E one _ hU hb
  have slacks : Γ ⊢[PRAAx] positive (qsub e X) ⋏ positive (qsub e Y) := by
    refine .orE (le_total (numeratorOf (fstT X)).neg (numeratorOf (fstT X)).pos) ?_ ?_
    · have hX : (le (numeratorOf (fstT X)).neg (numeratorOf (fstT X)).pos :: Γ) ⊢[PRAAx] positive X :=
        .andI hax.wk Prf.hyp0
      exact .andI (slack_of_bounded X _ hU.wk (qsub_canonical _ _) hX hb.wk)
        (positive_congr (qadd_congr (.eqRefl _) rY.wk.eqSymm) (positive_add _ _ he.wk hX))
    · have axY : (le (numeratorOf (fstT X)).pos (numeratorOf (fstT X)).neg :: Γ) ⊢[PRAAx] axis Y :=
        axis_congr rX.wk (axis_negative _ hax.wk)
      have sY : (le (numeratorOf (fstT X)).pos (numeratorOf (fstT X)).neg :: Γ) ⊢[PRAAx] sign (fstT Y) :=
        sign_congr ((fst_pair _ _).eqSymm.eqTrans (congrFst rX.wk)) (sign_negative _ Prf.hyp0)
      have hY : (le (numeratorOf (fstT X)).pos (numeratorOf (fstT X)).neg :: Γ) ⊢[PRAAx] positive Y := .andI axY sY
      exact .andI (positive_congr (qadd_congr (.eqRefl _) rX.wk.eqSymm) (positive_add _ _ he.wk hY))
        (slack_of_bounded Y _ hU.wk (qsub_canonical _ _) hY hbY.wk)
  have left : Γ ⊢[PRAAx] positive (qsub (qadd (qmul w E) (qmul (qadd e e) w)) a) :=
    positive_congr (slack_left a w E E' e).eqSymm (positive_add _ _ row.andE₁ (positive_multiply _ _ hw slacks.andE₁))
  have right : Γ ⊢[PRAAx] positive (qsub (qadd a (qmul (qadd e e) w)) (qmul w E)) :=
    positive_congr (slack_right_close a w E E' e).eqSymm
      (positive_add _ _ row.andE₂ (positive_multiply _ _ hw slacks.andE₂))
  have both : Γ ⊢[PRAAx] relative a (qmul w E) w (qadd e e) := .andI left right
  exact relative_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (half_precision s).eqSymm both

/-! ### Real truncated exponentials -/

theorem power_axis (q k : PTm n) (hq : Γ ⊢[PRAAx] axis q) : Γ ⊢[PRAAx] axis (power q k) := by
  let x := Syn.shift q
  let Δ := Γ.map Fm.shift
  let motive : Fm PTm (n+1) := axis (power x (var 0))
  have hx : Δ ⊢[PRAAx] axis x := by simpa [Fm.shift,Syn.shift,x,Δ] using hq.shift
  have all : Γ ⊢[PRAAx] .all motive := by
    ipra_qfind (by simp [motive,axis,RationalArgmin.rationalEq,Fm.QF]) [motive, x, subst_axis, subst_power]
    · exact axis_congr (GaussianRationalReciprocal.power_zero q).eqSymm axis_one
    · exact axis_congr (GaussianRationalReciprocal.power_succ x (var 0)).eqSymm (axis_multiply _ _ Prf.hyp0 hx.wk)
  ipra_simpa_inst [motive,x,subst_axis,subst_power] using all.allE k

/-- The truncated exponential of a real rational is real. -/
theorem exp_axis (h K : PTm n) (hh : Γ ⊢[PRAAx] axis h) : Γ ⊢[PRAAx] axis (truncatedExp h K) := by
  have hh' : Γ.map Fm.shift ⊢[PRAAx] axis (Syn.shift h) := by simpa [Fm.shift,Syn.shift] using hh.shift
  have rows : Γ ⊢[PRAAx] rowAxes scalarBody h := by
    refine .allI ?_
    rw [scalar_body_at]
    exact axis_multiply _ _ (positive_inverse_factorial _).andE₁ (power_axis _ _ hh')
  exact sum_axis scalarBody K h rows

/-! ### One node -/

/-- `|L - λ| ≤ A/B` gives `|(u/v)L/2 - (u/v)λ/2| ≤ A u/(2 B v)`. -/
theorem half_close (u v L l A B : PTm n) (hv : Γ ⊢[PRAAx] le one v) (hB : Γ ⊢[PRAAx] le one B)
    (hd : Γ ⊢[PRAAx] distanceBounded L l A B) :
    Γ ⊢[PRAAx] distanceBounded (halfPoint (qmul (radiusPoint u v) L)) (halfPoint (qmul (radiusPoint u v) l))
      (A*(one*u)) (B*(two*v)) := by
  let k := qmul (radiusPoint one two) (radiusPoint u v)
  have e : ∀ z : PTm n, Γ ⊢[PRAAx] halfPoint (qmul (radiusPoint u v) z) ≐ qmul z k := fun z =>
    (qmul_associative _ _ _).eqSymm.eqTrans (qmul_commutative _ _)
  have hk : Γ ⊢[PRAAx] bounded k (one*u) (two*v) :=
    bounded_product _ _ _ _ _ _ Common.one_le_two hv (radius_bounded one two Common.one_le_two) (radius_bounded u v hv)
  have prod : Γ ⊢[PRAAx] bounded (qmul (qsub L l) k) (A*(one*u)) (B*(two*v)) :=
    bounded_product _ _ _ _ _ _ hB (positive_product _ _ Common.one_le_two hv) hd hk
  exact bound_congr ((qsub_mul_right L l k).eqSymm.eqTrans (qsub_congr (e L).eqSymm (e l).eqSymm))
    (.eqRefl _) (.eqRefl _) prod

/-- The comparison of the representative with the half argument `(u/v)L/2` from the one with
`(u/v)λ/2` at the next precision, when `|L - λ| ≤ A/B`, `|(u/v)L/2| ≤ R` and
`3^(R+1) A u 2^(s+1) ≤ 2 B v`. -/
theorem shift_of_log (q N b J c W u v L l R d s A B : PTm n)
    (hv : Γ ⊢[PRAAx] le one v) (hB : Γ ⊢[PRAAx] le one B)
    (hd : Γ ⊢[PRAAx] distanceBounded L l A B)
    (hR : Γ ⊢[PRAAx] bounded (halfPoint (qmul (radiusPoint u v) L)) R one)
    (hL : Γ ⊢[PRAAx] axis L) (hl : Γ ⊢[PRAAx] axis l)
    (guard : Γ ⊢[PRAAx] le (pw (num 3) (R+one)*(A*(one*u))*unit (succ s)) (B*(two*v)))
    (shift : Γ ⊢[PRAAx] shiftComparison q N b J c W (halfPoint (qmul (radiusPoint u v) l)) (succ d) (succ s)) :
    Γ ⊢[PRAAx] shiftComparison q N b J c W (halfPoint (qmul (radiusPoint u v) L)) (succ d) s := by
  let h := halfPoint (qmul (radiusPoint u v) L)
  let h' := halfPoint (qmul (radiusPoint u v) l)
  let D := A*(one*u)
  let Q := B*(two*v)
  let U := unit (succ s)
  let P3 := pw (num 3) (R+one)
  have hQ : Γ ⊢[PRAAx] le one Q := positive_product _ _ hB (positive_product _ _ Common.one_le_two hv)
  have hU : Γ ⊢[PRAAx] le one U := unit_positive _
  have close : Γ ⊢[PRAAx] distanceBounded h h' D Q := half_close u v L l A B hv hB hd
  have p3 : Γ ⊢[PRAAx] le one P3 := pw_one_le (by ipra_le 2) _
  have grow : Γ ⊢[PRAAx] le (D*U) (P3*D*U) :=
    le_congr (one_mul _) (by ipra_ring) (mul_le_mul_right (D*U) p3)
  have r1 : Γ ⊢[PRAAx] le (D*U) (one*Q) := le_congr (.eqRefl _) (one_mul _).eqSymm (le_trans grow guard)
  have d1 : Γ ⊢[PRAAx] distanceBounded h' h one U :=
    bounded_radius_mono _ _ _ _ _ hQ hU r1 (distance_symmetric h h' D Q hQ close)
  have hc' : Γ ⊢[PRAAx] canonical h' := qmul_canonical _ _
  have hR' : Γ ⊢[PRAAx] bounded h' (R+one) one := unit_near_bound h' h R (succ s) hc' hR d1
  have hR1 : Γ ⊢[PRAAx] bounded h (R+one) one :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) (le_refl one) (mul_le_mul_right one (le_add_right R one)) hR
  have lip : Γ ⊢[PRAAx] distanceBounded (truncatedExp h (succ d)) (truncatedExp h' (succ d)) (P3*D) Q :=
    scalar_sum_lipschitz h h' (R+one) D Q d hQ hR1 hR' close
  have r2 : Γ ⊢[PRAAx] le (P3*D*U) (one*Q) := le_congr (.eqRefl _) (one_mul _).eqSymm guard
  have dE : Γ ⊢[PRAAx] distanceBounded (truncatedExp h' (succ d)) (truncatedExp h (succ d)) one U :=
    bounded_radius_mono _ _ _ _ _ hQ hU r2 (distance_symmetric _ _ _ _ hQ lip)
  have hhalf : Γ ⊢[PRAAx] positive (radiusPoint one two) := actual_positive_fraction one two Common.one_le_two
  have hc : Γ ⊢[PRAAx] positive (radiusPoint u v) := actual_positive_fraction u v hv
  have ah : Γ ⊢[PRAAx] axis h := axis_multiply _ _ hhalf.andE₁ (axis_multiply _ _ hc.andE₁ hL)
  have ah' : Γ ⊢[PRAAx] axis h' := axis_multiply _ _ hhalf.andE₁ (axis_multiply _ _ hc.andE₁ hl)
  have hax : Γ ⊢[PRAAx] axis (qsub (truncatedExp h' (succ d)) (truncatedExp h (succ d))) :=
    axis_add _ _ (exp_axis h' _ ah') (axis_negative _ (exp_axis h _ ah))
  have hw := PrimeRemainderPositiveLaplaceExponentialRepresentative.sample_positive (Γ := Γ) q N b (J+c) W
  exact relative_of_close (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q N b J W)
    (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample q N b (J+c) W)
    (truncatedExp h (succ d)) (truncatedExp h' (succ d)) s hw shift hax dE

/-! ### The window -/

/-- The sample of the named logarithm of `N_i/b` at the clock `p ∸ v` of the base grid. -/
def logSample (g₀ : Grid) (i x : PTm n) : PTm n :=
  GaussianPositiveRationalLogarithm.sample (monus (scalarAt g₀.logClock x) (scalarAt g₀.gridClock x))
    (nodeNum g₀ i x) (nodeDen g₀ x)

/-- The comparison of the representative with the named-log argument `(u/v')λ_i/2` at the order
`d+1` and the precision `s+1`, at every node `i < M` of the base grid at the datum `x`. -/
def windowLog (g₀ : Grid) (M t d s x : PTm n) : Fm PTm n := .all
  (lt (var 0) (Syn.shift M) ⟶
    shiftComparison (scalarAt g₀.kernelClock (Syn.shift x)) (nodeNum g₀ (var 0) (Syn.shift x))
      (nodeDen g₀ (Syn.shift x)) (stepNumerator g₀ (Syn.shift t) (Syn.shift x)) (stepShift g₀ (Syn.shift x))
      (stepDenominator g₀ (Syn.shift x))
      (halfPoint (qmul (radiusPoint (scalarAt g₀.shiftNumerator (Syn.shift x)) (scalarAt g₀.shiftDenominator (Syn.shift x)))
        (logSample g₀ (var 0) (Syn.shift x))))
      (succ (Syn.shift d)) (succ (Syn.shift s)))

/-- The guards of the log comparison on the window `M` for the radius `R` and the precision `s`:
`1 ≤ v'`, `m (N_M + b) ≤ H`, and `3^(R+1) · 8u · 2^(s+1) ≤ 2^(p∸v) · 2v'`. -/
def logGuard (g₀ : Grid) (M R s x : PTm n) : Fm PTm n :=
  le one (scalarAt g₀.shiftDenominator x) ⋏
  le (meshScale g₀ x*(nodeNum g₀ M x+nodeDen g₀ x)) (scalarAt g₀.source.horizon x) ⋏
  le (pw (num 3) (R+one)*(num 8*(one*scalarAt g₀.shiftNumerator x))*unit (succ s))
    (unit (monus (scalarAt g₀.logClock x) (scalarAt g₀.gridClock x))*(two*scalarAt g₀.shiftDenominator x))
ipra_subst logGuard [nodeNum,nodeDen,meshScale,subst_scalarAt,subst_unit,PrimeRemainderDyadicCutoffBound.meshFactor]

/-- One node of the window. -/
theorem node_shift_of_log (g₀ : Grid) (i M t d s R x : PTm n) (hi : Γ ⊢[PRAAx] lt i M)
    (guard : Γ ⊢[PRAAx] logGuard g₀ M R s x)
    (half : Γ ⊢[PRAAx] bounded (halfPoint (argument g₀ i x)) R one)
    (row : Γ ⊢[PRAAx] shiftComparison (scalarAt g₀.kernelClock x) (nodeNum g₀ i x) (nodeDen g₀ x)
      (stepNumerator g₀ t x) (stepShift g₀ x) (stepDenominator g₀ x)
      (halfPoint (qmul (radiusPoint (scalarAt g₀.shiftNumerator x) (scalarAt g₀.shiftDenominator x)) (logSample g₀ i x)))
      (succ d) (succ s)) :
    Γ ⊢[PRAAx] shiftComparison (scalarAt g₀.kernelClock x) (nodeNum g₀ i x) (nodeDen g₀ x)
      (stepNumerator g₀ t x) (stepShift g₀ x) (stepDenominator g₀ x) (halfPoint (argument g₀ i x)) (succ d) s := by
  let N := nodeNum g₀ i x
  let b := nodeDen g₀ x
  let H := scalarAt g₀.source.horizon x
  have hv : Γ ⊢[PRAAx] le one (scalarAt g₀.shiftDenominator x) := guard.andE₁
  have hNi : Γ ⊢[PRAAx] le N (nodeNum g₀ M x) := add_le_add_left _ (add_le_add_left _ (le_of_lt hi))
  have hH : Γ ⊢[PRAAx] le (meshScale g₀ x*(N+b)) H :=
    le_trans (mul_le_mul_left _ (add_le_add_right _ hNi)) guard.andE₂.andE₁
  have hlog := log_against_name N (scalarAt g₀.gridClock x) (scalarAt g₀.logClock x) H (le_add_right _ _) hH
  have hL : Γ ⊢[PRAAx] axis (logPoint N b (meshScale g₀ x) H) := (log_positive _ _ _ _).andE₁
  have hl : Γ ⊢[PRAAx] axis (logSample g₀ i x) := GaussianPositiveRationalLogarithm.sample_axis _ _ _
  exact shift_of_log _ _ _ _ _ _ (scalarAt g₀.shiftNumerator x) (scalarAt g₀.shiftDenominator x)
    (logPoint N b (meshScale g₀ x) H) (logSample g₀ i x) R d s (num 8) _ hv (unit_positive _) hlog half hL hl
    guard.andE₂.andE₂ row

/-- `windowShift` at the order `d+1` and the precision `s` from the comparison with the named-log
argument at the precision `s+1`, the half-argument bound and the log guards. -/
theorem window_shift_of_log (g₀ : Grid) (M t d s R x : PTm n)
    (half : Γ ⊢[PRAAx] halfBounded (argumentBody g₀) M x R)
    (guard : Γ ⊢[PRAAx] logGuard g₀ M R s x)
    (log : Γ ⊢[PRAAx] windowLog g₀ M t d s x) :
    Γ ⊢[PRAAx] windowShift g₀ M t (succ d) s x := by
  have guard' : Γ.map Fm.shift ⊢[PRAAx] logGuard g₀ (Syn.shift M) (Syn.shift R) (Syn.shift s) (Syn.shift x) := by
    simpa only [Fm.shift,subst_logGuard,Syn.shift] using guard.shift
  unfold windowShift
  refine .allI (.impI ?_)
  have half' := half.allOpen.wk.impE Prf.hyp0
  rw [argument_body_at] at half'
  have row := log.allOpen.wk.impE Prf.hyp0
  have out := node_shift_of_log g₀ (var 0) (Syn.shift M) (Syn.shift t) (Syn.shift d) (Syn.shift s) (Syn.shift R)
    (Syn.shift x) Prf.hyp0 guard'.wk half' row
  simpa only [Syn.shift,ConciseIPRA.PTm.subst_succ] using out

#print axioms relative_of_close
#print axioms shift_of_log
#print axioms window_shift_of_log

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KernelExpLog
