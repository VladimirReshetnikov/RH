import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLargeValueMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLargeValuePower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLargeValuePacking
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHSourceFloorRegion
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# A large logarithmic derivative of the principal table from a failed source floor

Notation. `P = source q J (reportSplitStage q J L + 1)` is the stored table of
`(s - 1)·L(s, χ₀)`; a node is a chart point `z = chartPoint (vertexCenter J S H j) u`, representing
`s = a/b + it`; `m = marginPoint J H z` is the point `1 + it` of the same horizontal line
(`RHLargeValueMargin`); `μ = meshExponent q J L`; `M = normCap q J`;

  `E₀ = marginDen q J H = denominator q J (H+4) (rate q J) + 12 q`

is the denominator of the floor `|P(m)| ≥ 3/E₀` at the margin point.

For a threshold `τ ≥ 1` the walk is the straight segment from `m` to `z` in
`N = walkCount = K·5τ` equal steps, `K = walkBlock = 12 M E₀ 2^(5τ) + 1`; `walkIndex` is the search
index of `RHLargeValuePacking.foundIndex` for the table recentred at `m`, `foundOffset` the
corresponding offset `w' = (i/N)(z - m)` and `foundPoint = m + w'` the point of the evaluator
chart.

**`failed_floor_large`.** Suppose the node facts `1 ≤ q`, `8 ≤ L`, `1 ≤ S`, `H ≤ J + 8`, `j ≤ 2HS`,
`|u| ≤ 1`, and

* `pay`:    the stage payment `cost q J · E ≤ 2^(prescribedStage q J L)` of the line one;
* `hhalf`, `hab`: `b ≤ 2a` and `a ≤ b`, i.e. `1/2 ≤ Re s ≤ 1`;
* `failed`: the failed floor `|P(z)| < 3/2^(μ+2)` (`RHSourceFloorRegion.failedFloorAt`);
* `room`:   `E₀ · 2^(5τ) < 2^(μ+2)`.

Then (`largeValueAt q J L S H j u τ`) `i = walkIndex < N` and the point `w = foundPoint` satisfies

    |P(w)| ≥ 3/(E₀·2^(5τ)),    |P'(w)/P(w)| ≥ 40τ/24 = 5τ/3,    |w - m| ≤ 1/2,

and `w - m = (i/N)·(z - m)` (`found_on_segment`): `w` lies on the horizontal segment from the margin
point to the node, `P(w) ≠ 0`, and the logarithmic derivative of `P` is at least `5τ/3` there.

**The relation between the threshold, `μ` and `E₀`.** The only constraint on `τ` is `room`:
`2^(5τ) < 2^(μ+2)/E₀`, that is `A = 5τ/3 < (μ + 2 - log₂ E₀)/3`. It is the gap inequality
`e·v·(c+2)^N < u·c^N·f` of the search with `c = 4K`, `(c+2)^N ≤ 2^(5τ) c^N`
(`RHLargeValuePower.power_gain`); the two payments hold for the chosen `K` with no further
condition. `room_of_payment` derives `room` at `q = 1` from `pay` whenever `5τ + 3 ≤ 55·majorantBits 1 J`
(because `μ + 2 = prescribedStage + 55·majorantBits - 2`), and `room_fixed` for `τ = 197`
(`majorantBits ≥ 18`): there the threshold is `A = 985/3 > 328`.

Not proved here: `pay`, `hhalf`, `hab`, `failed` and the node facts are hypotheses (the first is
`CountedDiskPrincipalPhysicalBudget.center_payment` at the report parameters; the others are in
the context of `RHSourceFloorExclusion.exclusionContext`). No contradiction is derived: a large
logarithmic derivative at one point is not refuted here.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLargeValueSearch

open_ipra
open LeanProofs.IPRA.Analysis
open CountedDiskPrincipalBoundaryCoordinates (realNumerator)
open CountedDiskPrincipalBoundaryGeometry (chart_query_radius)
open CountedDiskPrincipalMeshBudget (meshExponent)
open CountedDiskPrincipalOrdinateBand (rate)
open CountedDiskPrincipalPhysicalCoordinates (chart_height)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (canonical evaluate qadd qadd_canonical qmul qmul_canonical qzero)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open GaussianRationalL1 (rawDen)
open GaussianRationalLowerBounds (lower lower_congr)
open GaussianRationalMetric (bounded qsub qsub_canonical)
open GaussianRationalReciprocal (bound_congr bounded_product)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qmul_zero_left qmul_zero_right qzero_add)
open GaussianRationalTranslation (evaluate_congr)
open GaussianRationalTravelScaling (inverse_radius)
open LargeValueChain (logDeriv)
open PrincipalPrescribedOrdinateCenter (denominator)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalRightUniformDerivative (normCap)
open PrincipalTaylorPrescribedBudget (majorantBits majorant_caps prescribedStage prescribed_stage_eq)
open PrincipalTaylorSplit (source)
open QuadraticTaylorSplit (horizon)
open QuarticTaylorCoefficientProgram (anchor)
open ValuePathSegment (segPoint)
open RHLargeValueRecentre (recentredTable recentred_length recentred_evaluation recentred_log_deriv)
open RHLargeValueMargin (marginPoint margin_canonical margin_cap margin_lower node_half node_readback)
open RHLargeValuePower (blockLength block_positive block_pays walk_gain gap_arith slope_arith
  remainder_arith)
open RHLargeValuePacking (foundIndex walkPoint large_log_deriv_terms)
open RHSourceFloorRegion (failedFloorAt failed_bounded)

/-! ### The walk from the origin of the recentred coordinate -/

section Walk

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The start of a walk from the origin is the origin. -/
theorem seg_start (h : PTm n) : Γ ⊢[PRAAx] segPoint qzero h zero ≐ qzero := by
  ipra_gauss_eq using [segPoint, radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

/-- The end of the walk of `N` steps `e/N` from the origin is `e`. -/
theorem seg_end (N e : PTm n) (hN : Γ ⊢[PRAAx] le one N) (ce : Γ ⊢[PRAAx] canonical e) :
    Γ ⊢[PRAAx] segPoint qzero (qmul (radiusPoint one N) e) N ≐ e :=
  (qzero_add _ (qmul_canonical _ _)).eqTrans
    (qmul_roundtrip (radiusPoint N one) (radiusPoint one N) e
      (inverse_radius one N (le_refl one) hN) ce)

/-- `(24/40)·((40/24)·d) = d` for canonical `d`. -/
theorem scale_back (d : PTm n) (cd : Γ ⊢[PRAAx] canonical d) :
    Γ ⊢[PRAAx] qmul (radiusPoint (num 24) (num 40)) (qmul (radiusPoint (num 40) (num 24)) d) ≐ d :=
  qmul_roundtrip (radiusPoint (num 24) (num 40)) (radiusPoint (num 40) (num 24)) d
    (inverse_radius (num 40) (num 24) (Common.one_le_succ (num 39)) (Common.one_le_succ (num 23))) cd

/-- The point `(24/40)·(0 + i·((1/N)·((40/24)·d)))` of the walk is `(i/N)·d`. -/
theorem walk_on_segment (i N d : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] walkPoint (num 24) (num 40) qzero
        (qmul (radiusPoint one N) (qmul (radiusPoint (num 40) (num 24)) d)) i ≐
      qmul (radiusPoint i N) d := by
  ipra_gauss_eq with [hN] using [segPoint, radiusPoint, GaussianDominantPairAlgebra.radiusNumerator]

theorem five_sixths : Γ ⊢[PRAAx] le (num 5*succ (num 5)) (num 5*num 6 : PTm n) := by ipra_le!

theorem end_fits : Γ ⊢[PRAAx] le ((num 40*one)*num 6) (num 5*(num 24*two) : PTm n) := by ipra_le!

theorem half_fits : Γ ⊢[PRAAx] le ((num 24*num 5)*two) (one*(num 40*succ (num 5)) : PTm n) := by
  ipra_le!

/-- `3/(E·G) ≤ (3X)/(E·Y)` when `Y ≤ G·X`. -/
theorem value_fit (E G X Y : PTm n) (hY : Γ ⊢[PRAAx] le Y (G*X)) :
    Γ ⊢[PRAAx] le (num 3*(E*Y)) ((num 3*X)*(E*G)) := by
  have h := mul_le_mul_left (num 3*E) hY
  ipra_le! with [h]

end Walk

/-! ### The data of the walk at a node -/

section Data

variable {k : ℕ}

/-- The denominator `E₀` of the floor at the margin point. -/
def marginDen (q J H : PTm (k+1)) : PTm (k+1) := denominator q J (H+num 4) (rate q J)+num 12*q

/-- The block length `K` of the walk. -/
def walkBlock (q J H τ : PTm (k+1)) : PTm (k+1) := blockLength (normCap q J) (marginDen q J H) τ

/-- The number `N = K·5τ` of steps of the walk. -/
def walkCount (q J H τ : PTm (k+1)) : PTm (k+1) := walkBlock q J H τ*(num 5*τ)

/-- The step of the walk in the normalised coordinate: `(1/N)·((40/24)·(z - m))`. -/
def walkStep (q J S H j u τ : PTm (k+1)) : PTm (k+1) :=
  qmul (radiusPoint one (walkCount q J H τ))
    (qmul (radiusPoint (num 40) (num 24))
      (qsub (chartPoint (vertexCenter J S H j) u)
        (marginPoint J H (chartPoint (vertexCenter J S H j) u))))

/-- The search index of the walk. -/
def walkIndex (q J L S H j u τ : PTm (k+1)) : PTm (k+1) :=
  foundIndex
    (recentredTable q J (succ (reportSplitStage q J L))
      (marginPoint J H (chartPoint (vertexCenter J S H j) u)))
    (horizon q J (succ (reportSplitStage q J L))) (num 24) (num 40) τ qzero
    (walkStep q J S H j u τ) (walkCount q J H τ)

/-- The offset `w - m` of the found point from the margin point. -/
def foundOffset (q J L S H j u τ : PTm (k+1)) : PTm (k+1) :=
  walkPoint (num 24) (num 40) qzero (walkStep q J S H j u τ) (walkIndex q J L S H j u τ)

/-- The found point in the evaluator chart. -/
def foundPoint (q J L S H j u τ : PTm (k+1)) : PTm (k+1) :=
  qadd (marginPoint J H (chartPoint (vertexCenter J S H j) u)) (foundOffset q J L S H j u τ)

/-- The conclusion of the search at a node: the index is below the number of steps, and at the
found point `w`: `|P(w)| ≥ 3/(E₀·2^(5τ))`, `|P'(w)/P(w)| ≥ 40τ/24`, `|w - m| ≤ 1/2`. -/
def largeValueAt (q J L S H j u τ : PTm (k+1)) : Fm PTm (k+1) :=
  lt (walkIndex q J L S H j u τ) (walkCount q J H τ) ⋏
    (lower (evaluate (source q J (succ (reportSplitStage q J L))) (foundPoint q J L S H j u τ))
        (num 3) (marginDen q J H*unit (num 5*τ)) ⋏
      (lower (logDeriv (source q J (succ (reportSplitStage q J L))) (foundPoint q J L S H j u τ))
          (num 40*τ) (num 24*one) ⋏
        bounded (foundOffset q J L S H j u τ) one two))

end Data

/-! ### The large value -/

section Large

variable {k : ℕ} {Δ : List (Fm PTm (k+1))}

theorem walk_count_positive (q J H τ : PTm (k+1)) (hτ : Δ ⊢[PRAAx] le one τ) :
    Δ ⊢[PRAAx] le one (walkCount q J H τ) :=
  Common.one_le_mul _ _ (block_positive _ _ _)
    (Common.one_le_mul _ _ (Common.one_le_succ (num 4)) hτ)

/-- The found point lies on the segment from the margin point to the node:
`w - m = (i/N)·(z - m)`. -/
theorem found_on_segment (q J L S H j u τ : PTm (k+1)) (hτ : Δ ⊢[PRAAx] le one τ) :
    Δ ⊢[PRAAx] foundOffset q J L S H j u τ ≐
      qmul (radiusPoint (walkIndex q J L S H j u τ) (walkCount q J H τ))
        (qsub (chartPoint (vertexCenter J S H j) u)
          (marginPoint J H (chartPoint (vertexCenter J S H j) u))) :=
  walk_on_segment _ _ _ (walk_count_positive q J H τ hτ)

/-- **A large logarithmic derivative from a failed floor.** See the module documentation. -/
theorem failed_floor_large (q J L S H j u τ : PTm (k+1))
    (hq : Δ ⊢[PRAAx] le one q) (hL : Δ ⊢[PRAAx] le (num 8) L) (hS : Δ ⊢[PRAAx] le one S)
    (hH : Δ ⊢[PRAAx] le H (J+num 8)) (hj : Δ ⊢[PRAAx] le j (two*(H*S)))
    (hu : Δ ⊢[PRAAx] bounded u one one) (hτ : Δ ⊢[PRAAx] le one τ)
    (pay : Δ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost q J*
      denominator q J (H+num 4) (rate q J)) (unit (prescribedStage q J L)))
    (hhalf : Δ ⊢[PRAAx] le (rawDen (chartPoint (vertexCenter J S H j) u))
      (two*realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u)))
    (hab : Δ ⊢[PRAAx] le (realNumerator (anchor J) (chartPoint (vertexCenter J S H j) u))
      (rawDen (chartPoint (vertexCenter J S H j) u)))
    (failed : Δ ⊢[PRAAx] failedFloorAt q J L S H j u)
    (room : Δ ⊢[PRAAx] lt (marginDen q J H*unit (num 5*τ)) (unit (meshExponent q J L+two))) :
    Δ ⊢[PRAAx] largeValueAt q J L S H j u τ := by
  unfold largeValueAt
  let z := chartPoint (vertexCenter J S H j) u
  let kk := succ (reportSplitStage q J L)
  let m := marginPoint J H z
  let T := recentredTable q J kk m
  let E₀ := marginDen q J H
  let M := normCap q J
  let K := blockLength M E₀ τ
  let N := K*(num 5*τ)
  let c := num 4*K
  let G := pw two (num 5*τ)
  let X := pw c N
  let Y := pw (succ (succ c)) N
  let dd := qsub z m
  let ee := qmul (radiusPoint (num 40) (num 24)) dd
  let hs := qmul (radiusPoint one N) ee
  let F := unit (meshExponent q J L+two)
  have box := chart_height J S H j u hS hH hj hu
  have hz := chart_query_radius J S H j u hS hH hj hu
  have cz : Δ ⊢[PRAAx] canonical z := qadd_canonical _ _
  have hK : Δ ⊢[PRAAx] le one K := block_positive M E₀ τ
  have hN : Δ ⊢[PRAAx] le one N := walk_count_positive q J H τ hτ
  have h24 : Δ ⊢[PRAAx] le one (num 24) := Common.one_le_succ (num 23)
  have h40 : Δ ⊢[PRAAx] le one (num 40) := Common.one_le_succ (num 39)
  have h6 : Δ ⊢[PRAAx] le one (num 6) := Common.one_le_succ (num 5)
  have h3 : Δ ⊢[PRAAx] le one (num 3) := Common.one_le_succ (num 2)
  have h48 : Δ ⊢[PRAAx] le one (num 24*two) := Common.one_le_mul _ _ h24 Common.one_le_two
  have hb : Δ ⊢[PRAAx] le one (N*(num 24*two)) := Common.one_le_mul _ _ hN h48
  have hc : Δ ⊢[PRAAx] le one c := Common.one_le_mul _ _ (Common.one_le_succ (num 3)) hK
  have hE₀ : Δ ⊢[PRAAx] le one E₀ := le_trans (Common.one_le_succ _) (le_add_right _ _)
  have hG : Δ ⊢[PRAAx] le one G := unit_positive _
  have hd : Δ ⊢[PRAAx] bounded dd one two := node_half J H z hz box hhalf hab
  have he : Δ ⊢[PRAAx] bounded ee (num 40*one) (num 24*two) :=
    bounded_product _ _ _ _ _ _ h24 Common.one_le_two (radius_bounded _ _ h24) hd
  have hh : Δ ⊢[PRAAx] bounded hs (one*(num 40*one)) (N*(num 24*two)) :=
    bounded_product _ _ _ _ _ _ hN h48 (radius_bounded one N hN) he
  have eEnd : Δ ⊢[PRAAx] segPoint qzero hs N ≐ ee := seg_end N ee hN (qmul_canonical _ _)
  have inside0 : Δ ⊢[PRAAx] bounded (segPoint qzero hs zero) (num 5) (num 6) :=
    bound_congr (seg_start hs).eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ zero one (num 5) (num 6) (le_refl one) h6
        (le_congr (zero_mul _).eqSymm (.eqRefl _) (zero_le _)) MetricTactics.bounded_qzero)
  have insideN : Δ ⊢[PRAAx] bounded (segPoint qzero hs N) (num 5) (num 6) :=
    bound_congr eEnd.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono ee (num 40*one) (num 24*two) (num 5) (num 6) h48 h6 end_fits he)
  have eStart : Δ ⊢[PRAAx] walkPoint (num 24) (num 40) qzero hs zero ≐ qzero :=
    (qmul_congr (.eqRefl _) (seg_start hs)).eqTrans (qmul_zero_right _)
  have eFinish : Δ ⊢[PRAAx] walkPoint (num 24) (num 40) qzero hs N ≐ dd :=
    (qmul_congr (.eqRefl _) eEnd).eqTrans (scale_back dd (qsub_canonical z m))
  have floor := margin_lower q J L H z hq hL hH box pay
  have start : Δ ⊢[PRAAx] lower (evaluate T (walkPoint (num 24) (num 40) qzero hs zero)) (num 3) E₀ :=
    lower_congr ((evaluate_congr (.eqRefl T) eStart).eqTrans
      ((recentred_evaluation q J kk m qzero).eqTrans (evaluate_congr (.eqRefl _)
        (GaussianReciprocalHorner.qadd_zero_right m (margin_canonical J H z))))).eqSymm
      (.eqRefl _) (.eqRefl _) floor
  have small : Δ ⊢[PRAAx] bounded (evaluate T (walkPoint (num 24) (num 40) qzero hs N)) (num 3) F :=
    bound_congr ((evaluate_congr (.eqRefl T) eFinish).eqTrans
      ((recentred_evaluation q J kk m dd).eqTrans (evaluate_congr (.eqRefl _)
        (node_readback J H z cz)))).eqSymm (.eqRefl _) (.eqRefl _) (failed_bounded failed)
  have hY : Δ ⊢[PRAAx] le Y (G*X) := walk_gain K τ
  have hX : Δ ⊢[PRAAx] le one X := pw_one_le hc N
  have res := large_log_deriv_terms T (horizon q J kk) (num 24) (num 40) τ qzero hs M (num 5)
    (one*(num 40*one)) (N*(num 24*two)) c (num 3) E₀ N (num 3) F (num 5) (num 6)
    (recentred_length q J kk m) h24 h40 (margin_cap q J H z kk hq hH box)
    h3 hE₀ hc hb (unit_positive _) h6 five_sixths inside0 insideN hh start small
    (gap_arith E₀ F G X Y hY hX room) (slope_arith K τ hK)
    (remainder_arith M E₀ G K τ X Y hY (block_pays M E₀ τ) hK hτ)
  let i := foundIndex T (horizon q J kk) (num 24) (num 40) τ qzero hs N
  let w' := walkPoint (num 24) (num 40) qzero hs i
  have val : Δ ⊢[PRAAx] lower (evaluate (source q J kk) (qadd m w')) (num 3*X) (E₀*Y) :=
    lower_congr (recentred_evaluation q J kk m w') (.eqRefl _) (.eqRefl _) res.andE₂.andE₁
  have val' : Δ ⊢[PRAAx] lower (evaluate (source q J kk) (qadd m w')) (num 3) (E₀*G) :=
    lower_weaken _ (num 3) (E₀*G) (num 3*X) (E₀*Y) (Common.one_le_mul _ _ hE₀ hG)
      (Common.one_le_mul _ _ hE₀ (pw_one_le (Common.one_le_succ (succ c)) N))
      (value_fit E₀ G X Y hY) val
  have ld : Δ ⊢[PRAAx] lower (logDeriv (source q J kk) (qadd m w')) (num 40*τ) (num 24*one) :=
    lower_congr (recentred_log_deriv q J kk m w') (.eqRefl _) (.eqRefl _) res.andE₂.andE₂.andE₁
  have off : Δ ⊢[PRAAx] bounded w' one two :=
    bounded_radius_mono w' (num 24*num 5) (num 40*succ (num 5)) one two
      (Common.one_le_mul _ _ h40 (Common.one_le_succ (num 5))) Common.one_le_two half_fits
      res.andE₂.andE₂.andE₂
  exact .andI res.andE₁ (.andI val' (.andI ld off))

/-! ### The room, from the stage payment -/

/-- `7 E ≤ U` gives `E + 12 < 2 U`. -/
theorem double_room (E U : PTm (k+1)) (hE : Δ ⊢[PRAAx] le one E)
    (h : Δ ⊢[PRAAx] le (num 7*E) U) : Δ ⊢[PRAAx] lt (E+num 12) (two*U) := by
  ipra_le! with [hE, h]

/-- `(E₀ G) < 2 U G` from `E₀ < 2U`, `1 ≤ G`. -/
theorem scaled_room (E₀ U G : PTm (k+1)) (hG : Δ ⊢[PRAAx] le one G)
    (h : Δ ⊢[PRAAx] lt E₀ (two*U)) : Δ ⊢[PRAAx] lt (E₀*G) (U*G*two) := by
  have h₁ : Δ ⊢[PRAAx] le (succ E₀*G) ((two*U)*G) := mul_le_mul_right G h
  ipra_le! with [h₁, hG]

/-- The exponents: `stage + 5τ + 1 ≤ μ + 2` when `5τ + 3 ≤ 55·majorantBits`. -/
theorem exponent_room (m g τ : PTm (k+1)) (hτ : Δ ⊢[PRAAx] le (num 5*τ+num 3) (num 55*m)) :
    Δ ⊢[PRAAx] le (succ (m*(num 13+num 11*g)+num 4+num 5*τ)) (m*(num 13+num 11*(g+num 5))+two) := by
  ipra_le! with [hτ]

/-- **The room at modulus one, from the stage payment.** If `5τ + 3 ≤ 55·majorantBits 1 J`, the
stage payment of the line one gives `E₀·2^(5τ) < 2^(μ+2)`. -/
theorem room_of_payment (J L H τ : PTm (k+1))
    (hτ : Δ ⊢[PRAAx] le (num 5*τ+num 3) (num 55*majorantBits one J))
    (pay : Δ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost one J*
      denominator one J (H+num 4) (rate one J)) (unit (prescribedStage one J L))) :
    Δ ⊢[PRAAx] lt (marginDen one J H*unit (num 5*τ)) (unit (meshExponent one J L+two)) := by
  let E := denominator one J (H+num 4) (rate one J)
  let st := prescribedStage one J L
  let U := unit st
  let G := unit (num 5*τ)
  have hE : Δ ⊢[PRAAx] le one E := Common.one_le_succ _
  have hc : Δ ⊢[PRAAx] le (num 7) (PrincipalPrescribedCofinalComparison.cost one J) :=
    le_trans (le_add_left _ _) (le_add_left _ _)
  have h7 : Δ ⊢[PRAAx] le (num 7*E) U := le_trans (mul_le_mul_right E hc) pay
  have r₁ : Δ ⊢[PRAAx] lt (E+num 12) (two*U) := double_room E U hE h7
  have r₂ : Δ ⊢[PRAAx] lt (E+num 12*one) (two*U) :=
    le_congr (congrSucc (congrAdd (.eqRefl E) (Common.mul_one_right (num 12)).eqSymm)) (.eqRefl _) r₁
  have r₃ : Δ ⊢[PRAAx] lt ((E+num 12*one)*G) (U*G*two) := scaled_room _ U G (unit_positive _) r₂
  have eU : Δ ⊢[PRAAx] unit (succ (st+num 5*τ)) ≐ U*G*two :=
    (pw_succ two (st+num 5*τ)).eqTrans (congrMul (pw_add two st (num 5*τ)) (.eqRefl two))
  have ex : Δ ⊢[PRAAx] le (succ (st+num 5*τ)) (meshExponent one J L+two) :=
    le_congr (congrSucc (congrAdd (prescribed_stage_eq one J L).eqSymm (.eqRefl _))) (.eqRefl _)
      (exponent_room (majorantBits one J) _ τ hτ)
  exact le_trans r₃ (le_congr eU (.eqRefl _) (unit_monotone ex))

/-- **The room for the fixed threshold `τ = 197`.** -/
theorem room_fixed (J L H : PTm (k+1))
    (pay : Δ ⊢[PRAAx] le (PrincipalPrescribedCofinalComparison.cost one J*
      denominator one J (H+num 4) (rate one J)) (unit (prescribedStage one J L))) :
    Δ ⊢[PRAAx] lt (marginDen one J H*unit (num 5*num 197)) (unit (meshExponent one J L+two)) := by
  have hm : Δ ⊢[PRAAx] le (num 18) (majorantBits one J) := (majorant_caps one J (le_refl one)).andE₁
  have hτ : Δ ⊢[PRAAx] le (num 5*num 197+num 3) (num 55*majorantBits one J) :=
    le_trans (le_of_eq_add (d := two) (by ipra_ring)) (mul_le_mul_left (num 55) hm)
  exact room_of_payment J L H (num 197) hτ pay

#print axioms found_on_segment
#print axioms failed_floor_large
#print axioms room_of_payment
#print axioms room_fixed

end Large

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLargeValueSearch
