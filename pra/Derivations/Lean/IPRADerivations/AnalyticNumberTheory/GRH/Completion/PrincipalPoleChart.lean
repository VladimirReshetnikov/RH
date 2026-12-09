import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ChartDictionaryAffine
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalGuard
import IPRADerivations.Foundations.PowerTactics

/-!
# The pole-corrected principal table in a chart centred at `s = 1`

`PrincipalTaylorSplit.source q J k` is the scheduled Taylor table of the pole-corrected principal
function

  `G(s) = (s - 1)·L(s, χ₀)`,   `χ₀` the principal character mod `q`,

in the evaluator chart of `J`: `source q J k (w)` is the value at `s = A_J + w`, `A_J = anchor J`
(`= 1024·(J+12)²`), and the table is read on the inner disk `|w| ≤ (8A_J - 3)/8`, which reaches
the real abscissa `3/8`. The point `s = 1` has the coordinate `c = centeredVertex J 1 0 1 0`
(`= 1 - A_J`). Since `G` is entire and `G(1) = φ(q)/q ≠ 0`, the function analytic at `s = 1`
behind the principal column is

  `-G'/G(s) = -L'/L(s, χ₀) - 1/(s - 1)`,

and its germs are germs of the logarithmic derivative of this table about `c`. This module puts
the table into the chart format of the continuation about `s = 1` with the dilation `1/4`:

  `poleTable q J k (w) = source q J k (c + w/4)`   (`ChartDictionaryAffine.chartTable`),

so `w` sits at `s = 1 + w/4`. Proved, for every level `q ≥ 1`, chart `J` and stage `k`:

* `pole_table_length`, `pole_table_degree`: the length is `horizon q J k + 1`, and the degree is
  at least `1`;
* `centre_radius`, `pole_point_inner`: `|c| ≤ A_J - 1`, hence `c + w/4` lies in the inner disk
  `|·| ≤ (8A_J - 3)/8` of the table whenever `|w| ≤ 2`;
* `pole_table_cap`: the cap `|poleTable q J k (w)| ≤ normCap q J` on `|w| ≤ 2`
  (`diskCap … (2·1) 1 (normCap q J) 1`, the cap format of `LogDerivGermDisk` with `L = 1`), from
  the stage-independent bound `PrincipalRightUniformDerivative.scheduled_bound`;
* `pole_table_centre`: the centre value of the chart table is `source q J k (c)`;
* `pole_table_margin`: at the report stages `k = reportStage q J u`, the margin
  `|poleTable(0)| = |G(1)| ≥ 1/(8q)` (`lower … 1 (poleDenominator q)`), from
  `CountedDiskPrincipalPoleCollar.stored_pole_lower` (which gives `3/(8q)`).

Not proved here: nothing is assumed beyond `1 ≤ q`. The cap is the coarse uniform cap
`normCap q J = sourceCoefficientCap q J · outerNumerator J`; the margin holds at the report stages
only (the stages at which the stored pole floor is proved).
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPoleChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open ComplexLogarithmRemainder (normSq_code)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_same)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded subst_radiusPoint)
open GaussianRationalHorner (canonical canonical_pair evaluate positive_product qadd qadd_canonical qmul
  qzero)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRationalPowerDifference (bounded_sum_same)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_zero_right)
open GaussianRationalTranslation (evaluate_congr)
open FinitePolePilotChain (diskCap subst_diskCap)
open LogDerivGermPoint (centre)
open ChartDictionaryAffine (chartTable chart_length chart_evaluation)
open CountedDiskPrincipalPoleCollar (stored_pole_lower)
open PrimeRemainderChartCenter (pole_point_eq_vertex scheduled_degree_positive)
open PrimeRemainderPrincipalLogDerivative (reportLength reportStage report_length_large)
open PrimeRemainderPrincipalRealLogDerivative (poleDenominator)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalRightUniformDerivative (innerNumerator normCap scheduled_bound)
open PrincipalTaylorSplit (source source_length)
open QuadraticRightBoxGrid (centeredVertex)
open QuadraticTaylorSplit (horizon)
open QuarticTaylorCoefficientProgram (anchor)
open QuarticTaylorBudgets (anchor_positive)
open RationalNormalForm (normalize_well_formed)
open RightGridVertexTranslation (vertexNumerator centered_vertex_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### Substitution lemmas for the defined terms -/

ipra_subst QuadraticRightBoxGrid.centeredVertex [RationalIntegerNormalization.subst_normalize,ZT.subst,
  QuarticTaylorCoefficientProgram.subst_anchor]
ipra_subst PrincipalRightUniformDerivative.innerNumerator [QuarticTaylorCoefficientProgram.subst_anchor,
  PTm.subst_num]
ipra_subst PrincipalRightUniformDerivative.outerNumerator
ipra_subst PrincipalRightUniformDerivative.normCap [PrincipalTaylorUniformCoefficientBound.subst_sourceCoefficientCap]
ipra_subst PrimeRemainderPrincipalRealLogDerivative.poleDenominator

/-! ### The chart about `s = 1` -/

/-- The coordinate of `s = 1` in the evaluator chart of `J`: `1 - A_J`. -/
def poleCentre (J : PTm n) : PTm n := centeredVertex J one zero one zero
/-- The dilation `1/4` of the pole chart. -/
def poleScale : PTm n := radiusPoint one (num 4)
/-- The pole-corrected principal table in the chart about `s = 1`: `w ↦ G(1 + w/4)`. -/
def poleTable (q J k : PTm n) : PTm n := chartTable (source q J k) (horizon q J k) (poleCentre J) poleScale

ipra_subst poleCentre [subst_centeredVertex]
ipra_subst poleScale [subst_radiusPoint,PTm.subst_num]
ipra_subst poleTable [ChartDictionaryAffine.subst_chartTable,PrincipalTaylorSplit.subst_source,
  QuadraticTaylorSplit.subst_horizon,subst_poleCentre,subst_poleScale]

theorem four_positive : Γ ⊢[PRAAx] le one (num 4 : PTm n) := Common.one_le_succ (num 3)
theorem eight_positive : Γ ⊢[PRAAx] le one (num 8 : PTm n) := Common.one_le_succ (num 7)

theorem pole_table_length (q J k : PTm n) :
    Γ ⊢[PRAAx] length (poleTable q J k) ≐ succ (horizon q J k) :=
  chart_length _ _ _ _

theorem pole_table_degree (q J k : PTm n) : Γ ⊢[PRAAx] le one (horizon q J k) :=
  scheduled_degree_positive q J k

/-- `poleTable q J k (w) = G(c + w/4)`. -/
theorem pole_table_evaluation (q J k w : PTm n) :
    Γ ⊢[PRAAx] evaluate (poleTable q J k) w ≐
      evaluate (source q J k) (qadd (poleCentre J) (qmul poleScale w)) :=
  chart_evaluation _ _ _ _ w (source_length q J k)

theorem pole_centre_canonical (J : PTm n) : Γ ⊢[PRAAx] canonical (poleCentre J) :=
  canonical_pair _ _ (normalize_well_formed _ _ (le_refl one)) (normalize_well_formed _ _ (le_refl one))

/-! ### The inner disk -/

/-- `|1 - A_J| ≤ A_J - 1`. -/
theorem centre_radius (J : PTm n) :
    Γ ⊢[PRAAx] bounded (poleCentre J) (monus (anchor J) one) one := by
  unfold poleCentre
  apply bounded_of_cleared _ _ _ _ _ (le_refl one) (le_refl one)
    (centered_vertex_represents J one zero one zero (le_refl one))
  have e := natEq (eq_add_of_le (anchor_positive (Γ := Γ) J))
  ipra_le 0 using
    simp only [vertexNumerator, normSq_code]
    simp only [ZT.toZ]
    ipra_simps
    rw [e]
    ring

/-- For `|w| ≤ 2` the point `c + w/4` lies in the inner disk of the evaluator chart. -/
theorem pole_point_inner (J w : PTm n) (hw : Γ ⊢[PRAAx] bounded w (two*one) one) :
    Γ ⊢[PRAAx] bounded (qadd (poleCentre J) (qmul poleScale w)) (innerNumerator J) (num 8) := by
  let G := monus (anchor J) one
  have hc : Γ ⊢[PRAAx] bounded (poleCentre J) (G*num 8) (num 8) :=
    bounded_radius_mono _ _ _ _ _ (le_refl one) eight_positive (le_of_eq_add (d := zero) (by ipra_ring))
      (centre_radius J)
  have hm : Γ ⊢[PRAAx] bounded (qmul poleScale w) (num 4) (num 8) :=
    bounded_radius_mono _ _ _ _ _ (positive_product _ _ four_positive (le_refl one)) eight_positive
      (le_of_eq_add (d := zero) (by ipra_ring))
      (bounded_product _ _ one (num 4) (two*one) one four_positive (le_refl one)
        (radius_bounded one (num 4) four_positive) hw)
  have eG := natEq (eq_add_of_le (anchor_positive (Γ := Γ) J))
  have eR := natEq (eq_add_of_le (PrincipalTaylorActiveRadius.three_le_eight_anchor (Γ := Γ) J))
  have fit : Γ ⊢[PRAAx] le (G*num 8+num 4) (innerNumerator J) := by
    ipra_le 1 using
      dsimp only [G,innerNumerator]
      try ipra_simps
      linear_combination 8*eG-eR
  exact bounded_radius_mono_same eight_positive fit
    (bounded_sum_same _ _ (G*num 8) (num 4) (num 8) eight_positive hc hm)

/-! ### The cap -/

theorem pole_cap_point (q J k w : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hw : Γ ⊢[PRAAx] bounded w (two*one) one) :
    Γ ⊢[PRAAx] bounded (evaluate (poleTable q J k) w) (normCap q J) one :=
  bound_congr (pole_table_evaluation q J k w).eqSymm (.eqRefl _) (.eqRefl _)
    (scheduled_bound q J k _ hq (pole_point_inner J w hw) (qadd_canonical _ _))

/-- **The cap of the pole chart.** `|G(1 + w/4)| ≤ normCap q J` for `|w| ≤ 2`. -/
theorem pole_table_cap (q J k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] diskCap (poleTable q J k) (two*one) one (normCap q J) one := by
  unfold diskCap
  ipra_enter [hw] with [hq] using [subst_poleTable,subst_normCap]
  exact pole_cap_point _ _ _ (var 0) hq hw

/-! ### The margin at the centre -/

/-- The centre value of the pole chart is the value of the table at `s = 1`. -/
theorem pole_table_centre (q J k : PTm n) :
    Γ ⊢[PRAAx] centre (poleTable q J k) ≐ evaluate (source q J k) (poleCentre J) :=
  (pole_table_evaluation q J k qzero).eqTrans (evaluate_congr (.eqRefl _)
    ((qadd_congr (.eqRefl _) (qmul_zero_right _)).eqTrans
      (GaussianReciprocalHorner.qadd_zero_right _ (pole_centre_canonical J))))

/-- **The margin at `s = 1`.** At a report stage, `|G(1)| ≥ 1/(8q)`. -/
theorem pole_table_margin (q J u : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] lower (centre (poleTable q J (reportStage q J u))) one (poleDenominator q) := by
  let k := reportStage q J u
  let B := poleDenominator q
  have hB : Γ ⊢[PRAAx] le one B := positive_product _ _ eight_positive hq
  have atPole : Γ ⊢[PRAAx] evaluate (source q J k) (CountedDiskPrincipalPoleCollar.polePoint J) ≐
      centre (poleTable q J k) :=
    (evaluate_congr (.eqRefl _) (pole_point_eq_vertex J)).eqTrans (pole_table_centre q J k).eqSymm
  have floor : Γ ⊢[PRAAx] lower (centre (poleTable q J k)) (num 3) B :=
    lower_congr atPole (.eqRefl _) (.eqRefl _) (stored_pole_lower q J (reportLength u) hq (report_length_large u))
  exact lower_weaken _ one B (num 3) B hB hB (le_of_eq_add (d := two*B) (by ipra_ring)) floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPoleChart
