import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PoleSumGerm

/-!
# The germs of the model with its poles displayed, in the chart format of the continuation

Notation of `PoleSumAlgebra`: in the chart coordinate `z` (the point `s = 0` at `r0`, the point `β`
at `rb`),

  `polarModel K rb q0 r0 Ru Wu Rt Wt z
      = Σ_t Wt_i/(z − Rt_i) + Σ_u Wu_i/(z − Ru_i) + K/(z − rb) + q0/(z − r0)`.

By `PoleSumAlgebra.regular_eq_reference` this is the reference model `Ψ` (`chartModel`) when the
weights are those of the root lists, `q0 = G(0)` and `κ = G(1)`. It has no pole at `s = 1`, and it
is NOT multiplied by the weight `φ·s(s − 1)` of `ModelGermWeighted.weightedSum`.

Let `c` be a centre at distance at least `δ = e/F` from every entry of `Rt`, of `Ru`, from `rb` and
from `r0` (`polarApart`), and let `M` be a natural bound of all weights, of `K` and of `q0`
(`polarBounds`). With `N_t = length Rt`, `N_u = length Ru`:

* `polarGerm … c d`: the sum of the germs `PoleSumGerm.poleSumGerm` of the two weighted pole sums
  and of `K·poleGerm rb c d`, `q0·poleGerm r0 c d`; `polar_germ_length`, `polar_germ_canonical`,
  `polar_germ_evaluation` (no hypothesis: there is no polynomial part, hence no condition on `d`);
* `polar_germ_error`: for `J ≥ 2` and `|w| ≤ δ/J`,

      `|polarModel(c + w) − polarGerm(w)| ≤ A/(e·J^(d+1))`,   `A = (N_t + N_u + 2)·M·2F`

  (`polarRadius`);
* `polar_germ_cap_point`: `|polarGerm(w)| ≤ C/e` on `|w| ≤ δ/2`, `C = (N_t + N_u + 2)·M·3F`
  (`polarCap`);
* `polarChart … c μ d (ζ) = polarGerm(μ·ζ)`: the dilation by the step vector `μ` (the next centre
  is `c + μ/2`), with `polar_chart_length`, `polar_chart_canonical`, `polar_chart_error` (on
  `|ζ| ≤ ρ/S` with `(U/V)·(ρ/S) ≤ e/(J·F)`, `|μ| ≤ U/V`), `polar_chart_cap` (on `|ζ| ≤ ρ/S` with
  `(U/V)·(ρ/S) ≤ e/(2F)`);
* `polar_overlap`: **the change of centre, with a low degree at the new centre.** If
  `c' = c + μ/2`, both centres are separated, `(U/V)·(3/4) ≤ e/(2F)`, `(U/V)·(1/8) ≤ e/(J·F)` and

      `A·2^(k+1) ≤ e·2^(d+1)`,   `A·2^(k+1) ≤ e·J^(d'+1)`,

  then `chartOverlap (polarChart … c' μ d') (polarChart … c μ d) k`
  (`FinitePolePilotTransfer.chartOverlap`: `|New(v/8) − Old((4+v)/8)| ≤ 2^-k` for `|v| ≤ 1`).

Not proved here: the separations (`polarApart`) at each centre, the bounds (`polarBounds`), the
step equation, the bound of `μ`, the reaches, `2 ≤ J` and the precision relations are hypotheses.
The error carries `(N_t + N_u + 2)·M` with one uniform bound `M`, not the sum of the moduli of the
weights.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleSumChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianCoefficientNameBounds (unit unit_positive subst_unit)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalCoefficientScaling (scaled subst_scaled scaled_length evaluation_linearity)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono
  distance_triangle_same)
open GaussianRationalHorner (evaluate positive_product qadd qmul subst_qadd subst_qmul)
open GaussianRationalLowerBounds (lower subst_lower)
open GaussianRationalMetric (bounded distanceBounded qsub subst_bounded subst_qsub)
open GaussianRationalPolynomialDilation (dilated dilated_length dilated_canonical
  dilation_evaluation subst_dilated)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (reciprocal bound_congr bounded_product bounded_product_one_left)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qadd_congr)
open FinitePolePilotChain (diskCap subst_diskCap)
open FinitePolePilotTransfer (chartOverlap subst_chartOverlap)
open PrimeRemainderLaplaceCauchyDiskCaps (canonicalCoefficients)
open LogDerivGermOverlap (old_point_bound)
open ChartDictionaryGerms (sumTable subst_sumTable sum_length sum_canonical sum_evaluation
  canonical_of_all)
open ChartDictionaryAffine (chart_point_shift)
open TubeMarksNodes (factorsApart subst_factorsApart)
open ModelGermPole (poleGerm subst_poleGerm pole_germ_length pole_germ_cap_point unit_succ)
open ModelGermOverlap (chart_point_inner)
open ModelJoinSharp (pole_germ_error_sharp chart_point_small)
open AgreementChainModel (wide_of_overlap four_positive)
open PoleSumAlgebra (poleSum polarModel subst_polarModel)
open PoleSumGerm (weightsBounded subst_weightsBounded poleSumGerm subst_poleSumGerm
  pole_sum_germ_length pole_sum_germ_error pole_sum_germ_cap_point)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The hypotheses at a centre -/

/-- The centre `c` is at distance at least `e/F` from every entry of `Rt`, of `Ru`, from `rb` and
from `r0`. -/
def polarApart (rb r0 Ru Rt c e F : PTm n) : Fm PTm n :=
  factorsApart Rt c e F ⋏ factorsApart Ru c e F ⋏ lower (qsub c rb) e F ⋏ lower (qsub c r0) e F

/-- `|Wt_i| ≤ M`, `|Wu_i| ≤ M`, `|K| ≤ M`, `|q0| ≤ M`. -/
def polarBounds (K q0 Ru Wu Rt Wt M : PTm n) : Fm PTm n :=
  weightsBounded Wt (length Rt) M ⋏ weightsBounded Wu (length Ru) M ⋏ bounded K M one ⋏
    bounded q0 M one

ipra_subst polarApart
ipra_subst polarBounds [subst_length]

/-- `(N_t + N_u + 2)·M·2F`: the numerator of the error `A/(e·J^(d+1))` of a germ of degree `d`. -/
abbrev polarRadius (Ru Rt F M : PTm n) : PTm n :=
  ((length Rt*(M*(two*F))+length Ru*(M*(two*F)))+M*(two*F))+M*(two*F)

/-- `(N_t + N_u + 2)·M·3F`: the numerator of the cap `C/e` of a germ. -/
abbrev polarCap (Ru Rt F M : PTm n) : PTm n :=
  ((length Rt*(M*(num 3*F))+length Ru*(M*(num 3*F)))+M*(num 3*F))+M*(num 3*F)

theorem polar_model_congr {K rb q0 r0 Ru Wu Rt Wt z z' : PTm n} (hz : Γ ⊢[PRAAx] z ≐ z') :
    Γ ⊢[PRAAx] polarModel K rb q0 r0 Ru Wu Rt Wt z ≐ polarModel K rb q0 r0 Ru Wu Rt Wt z' := by
  ipra_congr (polarModel (var 0) (var 1) (var 2) (var 3) (var 4) (var 5) (var 6) (var 7) (var 8) : PTm 9)
    with [.eqRefl K, .eqRefl rb, .eqRefl q0, .eqRefl r0, .eqRefl Ru, .eqRefl Wu, .eqRefl Rt,
      .eqRefl Wt, hz]

/-! ### The germ -/

/-- The Taylor table of degree `d` of the model with its poles displayed about `c`, in the
variable `w = z − c`. -/
def polarGerm (K rb q0 r0 Ru Wu Rt Wt c d : PTm n) : PTm n :=
  sumTable
    (sumTable
      (sumTable (poleSumGerm Rt Wt (length Rt) c d) (poleSumGerm Ru Wu (length Ru) c d) d)
      (scaled (poleGerm rb c d) K) d)
    (scaled (poleGerm r0 c d) q0) d

ipra_subst polarGerm [subst_length]

theorem polar_germ_length (K rb q0 r0 Ru Wu Rt Wt c d : PTm n) :
    Γ ⊢[PRAAx] length (polarGerm K rb q0 r0 Ru Wu Rt Wt c d) ≐ succ d :=
  sum_length _ _ d

/-- The germ has canonical coefficients, in the format of the continuation. -/
theorem polar_germ_canonical (K rb q0 r0 Ru Wu Rt Wt c d J : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (polarGerm K rb q0 r0 Ru Wu Rt Wt c d) d J :=
  sum_canonical _ _ d J

/-- **The value of the germ.** -/
theorem polar_germ_evaluation (K rb q0 r0 Ru Wu Rt Wt c d w : PTm n) :
    Γ ⊢[PRAAx] evaluate (polarGerm K rb q0 r0 Ru Wu Rt Wt c d) w ≐
      qadd (qadd (qadd (evaluate (poleSumGerm Rt Wt (length Rt) c d) w)
            (evaluate (poleSumGerm Ru Wu (length Ru) c d) w))
          (qmul K (evaluate (poleGerm rb c d) w)))
        (qmul q0 (evaluate (poleGerm r0 c d) w)) :=
  (sum_evaluation _ _ d w (sum_length _ _ d)
      ((scaled_length _ _).eqTrans (pole_germ_length r0 c d))).eqTrans
    (qadd_congr
      ((sum_evaluation _ _ d w (sum_length _ _ d)
          ((scaled_length _ _).eqTrans (pole_germ_length rb c d))).eqTrans
        (qadd_congr
          (sum_evaluation _ _ d w (pole_sum_germ_length Rt Wt (length Rt) c d)
            (pole_sum_germ_length Ru Wu (length Ru) c d))
          (evaluation_linearity _ _ w)))
      (evaluation_linearity _ _ w))

private theorem error_core (a a' b b' x x' y y' : PTm n) :
    Γ ⊢[PRAAx] qadd (qadd (qadd (qsub a a') (qsub b b')) (qsub x x')) (qsub y y') ≐
      qsub (qadd (qadd (qadd a b) x) y) (qadd (qadd (qadd a' b') x') y') := by
  ipra_gauss_eq

/-- **The error of the germ, in the sharp form**: `A/(e·J^(d+1))` on `|w| ≤ e/(J·F)`, `J ≥ 2`. -/
theorem polar_germ_error (K rb q0 r0 Ru Wu Rt Wt c d e F M J w : PTm n) (he : Γ ⊢[PRAAx] le one e)
    (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M) (hw : Γ ⊢[PRAAx] bounded w e (J*F)) :
    Γ ⊢[PRAAx] distanceBounded (polarModel K rb q0 r0 Ru Wu Rt Wt (qadd c w))
      (evaluate (polarGerm K rb q0 r0 Ru Wu Rt Wt c d) w) (polarRadius Ru Rt F M) (e*pw J (succ d)) := by
  have hden : Γ ⊢[PRAAx] le one (e*pw J (succ d)) :=
    positive_product _ _ he (pw_one_le (le_trans Common.one_le_two hJ) _)
  have et := pole_sum_germ_error Rt Wt (length Rt) c d e F M J w he hF hJ (le_refl _) bnd.andE₁
    far.andE₁ hw
  have eu := pole_sum_germ_error Ru Wu (length Ru) c d e F M J w he hF hJ (le_refl _)
    bnd.andE₂.andE₁ far.andE₂.andE₁ hw
  have eb : Γ ⊢[PRAAx] distanceBounded (qmul K (reciprocal (qsub (qadd c w) rb)))
      (qmul K (evaluate (poleGerm rb c d) w)) (M*(two*F)) (e*pw J (succ d)) :=
    distance_mul_left_one hden bnd.andE₂.andE₂.andE₁
      (pole_germ_error_sharp rb c d e F J w he hF hJ far.andE₂.andE₂.andE₁ hw)
  have e0 : Γ ⊢[PRAAx] distanceBounded (qmul q0 (reciprocal (qsub (qadd c w) r0)))
      (qmul q0 (evaluate (poleGerm r0 c d) w)) (M*(two*F)) (e*pw J (succ d)) :=
    distance_mul_left_one hden bnd.andE₂.andE₂.andE₂
      (pole_germ_error_sharp r0 c d e F J w he hF hJ far.andE₂.andE₂.andE₂ hw)
  exact distance_congr (.eqRefl _) (polar_germ_evaluation K rb q0 r0 Ru Wu Rt Wt c d w).eqSymm
    (.eqRefl _) (.eqRefl _)
    (bound_congr (error_core _ _ _ _ _ _ _ _) (.eqRefl _) (.eqRefl _)
      (bounded_sum_same _ _ _ _ _ hden
        (bounded_sum_same _ _ _ _ _ hden (bounded_sum_same _ _ _ _ _ hden et eu) eb) e0))

/-- **The cap of the germ at a point**: `C/e` on `|w| ≤ e/(2F)`. -/
theorem polar_germ_cap_point (K rb q0 r0 Ru Wu Rt Wt c d e F M w : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M) (hw : Γ ⊢[PRAAx] bounded w e (two*F)) :
    Γ ⊢[PRAAx] bounded (evaluate (polarGerm K rb q0 r0 Ru Wu Rt Wt c d) w) (polarCap Ru Rt F M) e :=
  bound_congr (polar_germ_evaluation K rb q0 r0 Ru Wu Rt Wt c d w).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_sum_same _ _ _ _ _ he
      (bounded_sum_same _ _ _ _ _ he
        (bounded_sum_same _ _ _ _ _ he
          (pole_sum_germ_cap_point Rt Wt (length Rt) c d e F M w he hF (le_refl _) bnd.andE₁
            far.andE₁ hw)
          (pole_sum_germ_cap_point Ru Wu (length Ru) c d e F M w he hF (le_refl _) bnd.andE₂.andE₁
            far.andE₂.andE₁ hw))
        (bounded_product_one_left he bnd.andE₂.andE₂.andE₁
          (pole_germ_cap_point rb c d e F w he hF far.andE₂.andE₂.andE₁ hw)))
      (bounded_product_one_left he bnd.andE₂.andE₂.andE₂
        (pole_germ_cap_point r0 c d e F w he hF far.andE₂.andE₂.andE₂ hw)))

/-! ### The dilated chart -/

/-- The germ about `c` in the chart with the step vector `μ`: `ζ ↦ polarGerm(μ·ζ)`. -/
def polarChart (K rb q0 r0 Ru Wu Rt Wt c μ d : PTm n) : PTm n :=
  dilated (polarGerm K rb q0 r0 Ru Wu Rt Wt c d) d μ

ipra_subst polarChart

theorem polar_chart_length (K rb q0 r0 Ru Wu Rt Wt c μ d : PTm n) :
    Γ ⊢[PRAAx] length (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) ≐ succ d :=
  dilated_length _ _ _

/-- `polarChart(ζ) = polarGerm(μ·ζ)`. -/
theorem polar_chart_evaluation (K rb q0 r0 Ru Wu Rt Wt c μ d ζ : PTm n) :
    Γ ⊢[PRAAx] evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) ζ ≐
      evaluate (polarGerm K rb q0 r0 Ru Wu Rt Wt c d) (qmul μ ζ) :=
  dilation_evaluation _ d μ ζ (polar_germ_length K rb q0 r0 Ru Wu Rt Wt c d)

theorem polar_chart_canonical (K rb q0 r0 Ru Wu Rt Wt c μ d J : PTm n) :
    Γ ⊢[PRAAx] canonicalCoefficients (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) d J :=
  canonical_of_all _ d J (polar_chart_length K rb q0 r0 Ru Wu Rt Wt c μ d) (dilated_canonical _ _ _)

/-- **The error of the chart at a point** of `|ζ| ≤ ρ/S`, `(U/V)·(ρ/S) ≤ e/(J·F)`. -/
theorem polar_chart_error (K rb q0 r0 Ru Wu Rt Wt c μ d e F M J U V ρ S ζ : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hV : Γ ⊢[PRAAx] le one V) (hS : Γ ⊢[PRAAx] le one S)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(J*F)) (e*(V*S)))
    (hζ : Γ ⊢[PRAAx] bounded ζ ρ S) :
    Γ ⊢[PRAAx] distanceBounded (polarModel K rb q0 r0 Ru Wu Rt Wt (qadd c (qmul μ ζ)))
      (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) ζ) (polarRadius Ru Rt F M)
      (e*pw J (succ d)) :=
  distance_congr (.eqRefl _) (polar_chart_evaluation K rb q0 r0 Ru Wu Rt Wt c μ d ζ).eqSymm (.eqRefl _)
    (.eqRefl _)
    (polar_germ_error K rb q0 r0 Ru Wu Rt Wt c d e F M J (qmul μ ζ) he hF hJ far bnd
      (chart_point_small μ e F J U V ρ S ζ hF (le_trans Common.one_le_two hJ) hV hS hμ reach hζ))

theorem polar_chart_cap_point (K rb q0 r0 Ru Wu Rt Wt c μ d e F M U V ρ S ζ : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hS : Γ ⊢[PRAAx] le one S) (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(two*F)) (e*(V*S)))
    (hζ : Γ ⊢[PRAAx] bounded ζ ρ S) :
    Γ ⊢[PRAAx] bounded (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) ζ) (polarCap Ru Rt F M) e :=
  bound_congr (polar_chart_evaluation K rb q0 r0 Ru Wu Rt Wt c μ d ζ).eqSymm (.eqRefl _) (.eqRefl _)
    (polar_germ_cap_point K rb q0 r0 Ru Wu Rt Wt c d e F M (qmul μ ζ) he hF far bnd
      (chart_point_inner μ e F U V ρ S ζ hF hV hS hμ reach hζ))

/-- **The cap of the chart** on `|ζ| ≤ ρ/S`, if `(U/V)·(ρ/S) ≤ e/(2F)`. -/
theorem polar_chart_cap (K rb q0 r0 Ru Wu Rt Wt c μ d e F M U V ρ S : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hV : Γ ⊢[PRAAx] le one V)
    (hS : Γ ⊢[PRAAx] le one S) (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M)
    (hμ : Γ ⊢[PRAAx] bounded μ U V) (reach : Γ ⊢[PRAAx] le (U*ρ*(two*F)) (e*(V*S))) :
    Γ ⊢[PRAAx] diskCap (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) ρ S (polarCap Ru Rt F M) e := by
  unfold diskCap
  ipra_enter [hz] with [he, hF, hV, hS, far, bnd, hμ, reach]
  exact polar_chart_cap_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) he hF hV hS far bnd hμ
    reach hz

/-! ### The change of centre -/

private theorem eight_positive : Γ ⊢[PRAAx] le one (num 8 : PTm n) := by ipra_pos

/-- The change of centre at one chart point, the new chart read on `|ζ| ≤ 1/8`. -/
theorem polar_overlap_point (K rb q0 r0 Ru Wu Rt Wt c c' μ d d' e F M U V J k v : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far' : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c' e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul μ LogDerivGermOverlap.half) ≐ c')
    (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (prec : Γ ⊢[PRAAx] le (polarRadius Ru Rt F M*unit (succ k)) (e*unit (succ d)))
    (prec' : Γ ⊢[PRAAx] le (polarRadius Ru Rt F M*unit (succ k)) (e*pw J (succ d')))
    (hv : Γ ⊢[PRAAx] bounded v one one) :
    Γ ⊢[PRAAx] distanceBounded
      (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c' μ d') (qmul (radiusPoint one (num 8)) v))
      (evaluate (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d)
        (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) one (unit k) := by
  have hJ1 := le_trans Common.one_le_two hJ
  have hden : Γ ⊢[PRAAx] le one (e*pw two (succ d)) := positive_product _ _ he (unit_positive _)
  have hden' : Γ ⊢[PRAAx] le one (e*pw J (succ d')) := positive_product _ _ he (pw_one_le hJ1 _)
  have hk := unit_positive (Γ := Γ) (succ k)
  have hz : Γ ⊢[PRAAx] qadd c' (qmul μ (qmul (radiusPoint one (num 8)) v)) ≐
      qadd c (qmul μ (qmul (radiusPoint one (num 8)) (qadd (radiusPoint (num 8) two) v))) :=
    (qadd_congr hstep.eqSymm (.eqRefl _)).eqTrans (chart_point_shift c μ v).eqSymm
  have hnew : Γ ⊢[PRAAx] bounded (qmul (radiusPoint one (num 8)) v) (one*one) (num 8*one) :=
    bounded_product _ v one (num 8) one one eight_positive (le_refl one)
      (radius_bounded one (num 8) eight_positive) hv
  have new := polar_chart_error K rb q0 r0 Ru Wu Rt Wt c' μ d' e F M J U V (one*one) (num 8*one) _
    he hF hJ hV (positive_product _ _ eight_positive (le_refl one)) far' bnd hμ
    (le_congr (by ipra_ring) (by ipra_ring) reachJ) hnew
  have old := polar_chart_error K rb q0 r0 Ru Wu Rt Wt c μ d e F M two U V (num 3) (num 4) _ he hF
    (le_refl two) hV four_positive far bnd hμ reach (wide_of_overlap _ (old_point_bound v hv))
  have new1 := distance_radius_mono _ _ _ _ one (unit (succ k)) hden' hk
    (le_congr (.eqRefl _) (one_mul _).eqSymm prec') new
  have old1 := distance_radius_mono _ _ _ _ one (unit (succ k)) hden hk
    (le_congr (.eqRefl _) (one_mul _).eqSymm prec) old
  have halves : Γ ⊢[PRAAx] le ((one+one)*unit k) (one*unit (succ k)) :=
    le_congr (show Γ ⊢[PRAAx] two*unit k ≐ (one+one)*unit k by ipra_ring)
      ((one_mul _).eqTrans (unit_succ k)).eqSymm (le_refl (two*unit k))
  exact distance_radius_mono _ _ (one+one) (unit (succ k)) one (unit k) hk (unit_positive k) halves
    (distance_triangle_same _ _ _ one one (unit (succ k)) hk
      (distance_symmetric _ _ _ _ hk new1)
      (distance_congr (polar_model_congr hz).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) old1))

/-- **The change of centre of the germs of the model with its poles displayed, with a low degree at
the new centre.** With `A = (N_t + N_u + 2)·M·2F`: if `c' = c + μ/2`, both centres are at distance
at least `e/F` from every pole, `|μ| ≤ U/V` with `(U/V)·(3/4) ≤ e/(2F)` and
`(U/V)·(1/8) ≤ e/(J·F)`, `J ≥ 2`, and `A·2^(k+1) ≤ e·2^(d+1)`, `A·2^(k+1) ≤ e·J^(d'+1)`, the chart of
degree `d'` at `c'` and the chart of degree `d` at `c` satisfy the change of centre with error
`2^-k`. -/
theorem polar_overlap (K rb q0 r0 Ru Wu Rt Wt c c' μ d d' e F M U V J k : PTm n)
    (he : Γ ⊢[PRAAx] le one e) (hF : Γ ⊢[PRAAx] le one F) (hJ : Γ ⊢[PRAAx] le two J)
    (hV : Γ ⊢[PRAAx] le one V)
    (far : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c e F)
    (far' : Γ ⊢[PRAAx] polarApart rb r0 Ru Rt c' e F)
    (bnd : Γ ⊢[PRAAx] polarBounds K q0 Ru Wu Rt Wt M)
    (hstep : Γ ⊢[PRAAx] qadd c (qmul μ LogDerivGermOverlap.half) ≐ c')
    (hμ : Γ ⊢[PRAAx] bounded μ U V)
    (reach : Γ ⊢[PRAAx] le (U*num 3*(two*F)) (e*(V*num 4)))
    (reachJ : Γ ⊢[PRAAx] le (U*(J*F)) (e*(V*num 8)))
    (prec : Γ ⊢[PRAAx] le (polarRadius Ru Rt F M*unit (succ k)) (e*unit (succ d)))
    (prec' : Γ ⊢[PRAAx] le (polarRadius Ru Rt F M*unit (succ k)) (e*pw J (succ d'))) :
    Γ ⊢[PRAAx] chartOverlap (polarChart K rb q0 r0 Ru Wu Rt Wt c' μ d')
      (polarChart K rb q0 r0 Ru Wu Rt Wt c μ d) k := by
  unfold chartOverlap
  ipra_enter [hv] with [he, hF, hJ, hV, far, far', bnd, hstep, hμ, reach, reachJ, prec, prec']
    using [subst_length, subst_polarApart, subst_polarBounds, subst_bounded, subst_polarChart,
      subst_qadd, subst_qmul, LogDerivGermOverlap.subst_half, PTm.subst_num, subst_unit,
      subst_radiusPoint]
  exact polar_overlap_point _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (var 0) he hF hJ hV far far' bnd
    hstep hμ reach reachJ prec prec' hv

#print axioms polar_germ_error
#print axioms polar_chart_cap
#print axioms polar_overlap

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PoleSumChart
