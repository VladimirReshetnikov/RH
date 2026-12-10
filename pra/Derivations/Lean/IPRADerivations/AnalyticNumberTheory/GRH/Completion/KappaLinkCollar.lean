import IPRADerivations.AnalyticNumberTheory.GRH.Completion.KappaLinkSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.FarRightLinks
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedCenterVertexCollar
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Kernel.RetainedLocalAxisMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderRetainedLogDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalUniformPole

/-!
# Margins of the tables at `s = 1` and at one real point below `1`

Notation: `scheduled q o J k w` is the value at the chart point `w` (centred variable of the chart
`J`) of the Taylor table of stage `k` of the nonprincipal character with ordinal `o < count q` of
the level `q` (`RetainedTaylorEvaluationName.scheduled`; `FarRightSums.ownTable q o J k` is this
table at the stage `k + 1`, the table that the split of stage `k` factors). `source q J k` is the
table of `(s − 1)·L(s, χ₀)` (`PrincipalTaylorSplit.source`). The chart point of `s = 1` is
`polePoint J ≐ centeredVertex J 1 0 1 0`. `denominator q = max(4q, stepDenFor true q 0 0)` and
`radiusDenominator q J = 2·denominator q·lipschitz q J` are those of `RetainedLocalAxisMargin`.

## Nonprincipal tables, every stage past one clock

`marginIndex q J = binaryLength (quotientCost q J) + 8`, `quotientCost` the cost of
`PrimeRemainderRetainedLogDerivative`. The clock does not depend on the ordinal.

* `collar_scheduled`: for every stage `k ≥ clock (marginIndex q J)` and every canonical `w` of the
  inner disk with `|w − (s = 1)| ≤ 1/(4·radiusDenominator q J)`:
  `|scheduled q o J k w| ≥ 1/(8·denominator q)`.
  (`RetainedCenterVertexCollar.stored_collar` with the margin
  `RetainedLocalAxisMargin.scaled_lower` of the Cauchy name; the name is read at a late index, the
  stored table at any stage past the clock.)
* `pole_scheduled`: the same at `w = polePoint J`.
* `belowOne J N = centeredVertex J (N+1) 0 N 0`: the chart point of the real point
  `x₁ = N/(N+1) = 1 − 1/(N+1)`; `below_one_near`: `|belowOne J N − (s = 1)| ≤ 1/D` for `D ≤ N + 1`.
* `margin_below_one`: `|scheduled q o J k (belowOne J N)| ≥ 1/(8·denominator q)` for `1 ≤ N`,
  `4·radiusDenominator q J ≤ N + 1`, `k ≥ clock (marginIndex q J)`.

## The principal table, report stages

* `principal_margin_below_one`: `|source q J (reportSplitStage q J L + 1) (belowOne J N)| ≥ 2/(8q)`
  for `8 ≤ L`, `1 ≤ N`, `CountedDiskPrincipalUniformPole.denominator q J ≤ N + 1`
  (`CountedDiskPrincipalUniformPole.stored_lower`).

## The product over the characters

* `valueBody`, `value_body_at`: the body with value `scheduled q o J k w` at the ordinal `o`;
* `untwisted_product_lower`: under the hypotheses of `collar_scheduled` for `w`,
  `|∏_{o < count q} scheduled q o J k w| ≥ 1/(8·denominator q)^(count q)`;
* `margin_below_one_product`: at `w = belowOne J N`,

      `|(∏_{o < count q} scheduled q o J k w) · source q J (reportSplitStage q J L + 1) (w)|
          ≥ 2/((8·denominator q)^(count q) · 8q)`.

  The right side does not depend on the stages `k`, `L`, nor on the chart `J`.

Not proved here (explicit hypotheses): `1 ≤ q`, `o < count q`, the stage conditions
`clock (marginIndex q J) ≤ k` (nonprincipal) and `8 ≤ L` (principal: only the report stages
`reportSplitStage q J L + 1`), and the size of `N`. Nothing is proved at a real point outside the
two disks about `s = 1`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.KappaLinkCollar

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open ChangedLevelGridMesh (centered_vertex_scale subst_centeredVertex)
open CountedDiskPrincipalPoleCollar (polePoint)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric distance_radius_mono_den
  distance_radius_mono_same)
open GaussianRationalFiniteProduct (qprod)
open GaussianRationalHorner (canonical canonical_pair evaluate positive_product qmul)
open GaussianRationalLowerBounds (lower lower_congr product_lower)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GeneratedExponentTables (count)
open GeneratedVertexNormSamples (values values_succ)
open PrimeRemainderChartCenter (pole_point_eq_vertex)
open PrimeRemainderRetainedCenterCofinality (center_admitted)
open PrimeRemainderRetainedLogDerivative (quotientCost floorDenominator)
open PrimeWindowTowerCharactersSum (quotientData)
open PrincipalRawPoleSample (lower_weaken)
open PrincipalRightRawDifference (adjacent_increment)
open PrincipalTaylorActiveRadius (centered_vertex_three_eighths_gap)
open QuadraticRightBoxGrid (centeredVertex)
open RationalNormalForm (normalize_well_formed)
open RetainedCenterVertexCollar (stored_collar vertex_source)
open RetainedEulerCenterReadback (lipschitz)
open RetainedLocalAxisMargin (denominator denominator_positive radiusDenominator radius_positive
  targetClock scaled_lower)
open RetainedTaylorDegreeBudget (innerNumerator)
open RetainedTaylorEvaluationName (clock scheduled source subst_scheduled)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open KappaLinkSearch (lowWitness product_lower_of_witness)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The clock of the margin -/

/-- The index of the Cauchy name from which the margin near `s = 1` is paid: the stored tables of
every stage `k ≥ clock (marginIndex q J)` have it. -/
def marginIndex (q J : PTm n) : PTm n := binaryLength (quotientCost q J)+num 8

theorem floor_le_cost (q J : PTm n) : Γ ⊢[PRAAx] le (two*denominator q) (quotientCost q J) :=
  show Γ ⊢[PRAAx] le (floorDenominator q)
    (floorDenominator q+derivativeCap q J*(floorDenominator q*floorDenominator q*two)) from
    le_add_right _ _

theorem margin_unit (q J : PTm n) :
    Γ ⊢[PRAAx] unit (marginIndex q J) ≐ unit (binaryLength (quotientCost q J))*num 256 :=
  (pw_add two (binaryLength (quotientCost q J)) (num 8)).eqTrans
    (congrMul (.eqRefl _) (pw_numeral 2 8))

/-- `6·radiusDenominator q J ≤ lipschitz q J·2^(marginIndex q J)`: the payment of
`RetainedCenterVertexCollar.stored_collar`. -/
theorem margin_pay (q J : PTm n) :
    Γ ⊢[PRAAx] le (num 6*radiusDenominator q J) (lipschitz q J*unit (marginIndex q J)) := by
  have hb := (binary_length_correct (Γ := Γ) (quotientCost q J)).andE₁
  have hc := floor_le_cost (Γ := Γ) q J
  have core : Γ ⊢[PRAAx] le (num 6*(two*denominator q*lipschitz q J))
      (lipschitz q J*(pw two (binaryLength (quotientCost q J))*num 256)) := by
    ipra_le 256 * 𝔞 (lipschitz q J) * sl hb + 256 * 𝔞 (lipschitz q J) * sl hc +
      500 * 𝔞 (lipschitz q J) * 𝔞 (denominator q)
  exact le_congr (.eqRefl _) (congrMul (.eqRefl _) (margin_unit q J).eqSymm) core

/-! ### Nonprincipal tables near `s = 1` -/

theorem pole_vertex_source (q o J : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) :
    Γ ⊢[PRAAx] source q o J (centeredVertex J one zero one zero) :=
  vertex_source q o J one zero one zero hq ho (le_refl _)
    (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (Common.one_le_succ (num 31)))
    (le_congr (.eqRefl _) (Common.mul_one_right _).eqSymm (Common.one_le_succ (num 3)))
    (zero_le _) (zero_le _)

/-- **The collar of a nonprincipal table about `s = 1`, at every stage past the clock.** -/
theorem collar_scheduled (q o J w k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q))
    (hw : Γ ⊢[PRAAx] canonical w ⋏ bounded w (innerNumerator J) (num 128))
    (near : Γ ⊢[PRAAx] distanceBounded w (centeredVertex J one zero one zero) one
      (num 4*radiusDenominator q J))
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex q J)) k) :
    Γ ⊢[PRAAx] lower (scheduled q o J k w) one (num 8*denominator q) := by
  have hE := radius_positive (Γ := Γ) q J
  have wSource : Γ ⊢[PRAAx] source q o J w := .andI (Common.pos_of_one_le hq) (.andI ho hw)
  have stored := stored_collar q o J (centeredVertex J one zero one zero) w (radiusDenominator q J)
    (marginIndex q J) (targetClock q o J+marginIndex q J) k (pole_vertex_source q o J hq ho) wSource
    hE (le_add_left _ _) hk (margin_pay q J) near
    (scaled_lower q o J (targetClock q o J+marginIndex q J) hq ho (le_add_right _ _))
  have read : Γ ⊢[PRAAx] lower (scheduled q o J k w) (lipschitz q J)
      (num 4*radiusDenominator q J) :=
    lower_congr (values_succ q J k w o ho) (.eqRefl _) (.eqRefl _) stored
  exact lower_weaken _ one (num 8*denominator q) (lipschitz q J) (num 4*radiusDenominator q J)
    (positive_product _ _ (Common.one_le_succ (num 7)) (denominator_positive q))
    (positive_product _ _ (Common.one_le_succ (num 3)) hE)
    (le_of_eq_add (d := zero) (by unfold radiusDenominator; ipra_ring)) read

/-- **A nonprincipal table at `s = 1`, at every stage past the clock.** -/
theorem pole_scheduled (q o J k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hk : Γ ⊢[PRAAx] le (clock (marginIndex q J)) k) :
    Γ ⊢[PRAAx] lower (scheduled q o J k (polePoint J)) one (num 8*denominator q) := by
  have hD : Γ ⊢[PRAAx] le one (num 4*radiusDenominator q J) :=
    positive_product _ _ (Common.one_le_succ (num 3)) (radius_positive q J)
  exact collar_scheduled q o J (polePoint J) k hq ho (center_admitted J)
    (distance_congr (pole_point_eq_vertex J).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _)
      (distance_radius_mono_same hD (zero_le one) (distance_refl_zero _ _ hD))) hk

/-! ### One real point below `1` -/

/-- The chart point of the real point `x₁ = N/(N+1) = 1 − 1/(N+1)`. -/
def belowOne (J N : PTm n) : PTm n := centeredVertex J (succ N) zero N zero

/-- The chart point of `s = 1` on the mesh of denominator `D`. -/
theorem pole_on_mesh (J D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] centeredVertex J one zero one zero ≐ centeredVertex J D zero D zero := by
  have read : Γ ⊢[PRAAx] centeredVertex J (one*D) zero (one*D) (zero*D) ≐
      centeredVertex J D zero D zero := by
    ipra_congr (centeredVertex (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
      with [.eqRefl J,one_mul D,.eqRefl zero,one_mul D,(by ipra_ring)] using [subst_centeredVertex]
  exact (centered_vertex_scale J one zero one zero D (le_refl one) hD).eqTrans read

/-- `|belowOne J N − (s = 1)| ≤ 1/D` for `D ≤ N + 1` (the distance is exactly `1/(N+1)`). -/
theorem below_one_near (J N D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (hN : Γ ⊢[PRAAx] le D (succ N)) :
    Γ ⊢[PRAAx] distanceBounded (belowOne J N) (centeredVertex J one zero one zero) one D := by
  have hS : Γ ⊢[PRAAx] le one (succ N) := Common.one_le_succ N
  have step : Γ ⊢[PRAAx] distanceBounded (centeredVertex J (succ N) zero (succ N) zero)
      (belowOne J N) one (succ N) :=
    bound_congr (adjacent_increment J (succ N) zero N zero hS).eqSymm (.eqRefl _) (.eqRefl _)
      (radius_bounded one (succ N) hS)
  exact distance_radius_mono_den hD hN
    (distance_symmetric _ _ _ _ hS
      (distance_congr (pole_on_mesh J (succ N) hS).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) step))

theorem below_one_canonical (J N : PTm n) : Γ ⊢[PRAAx] canonical (belowOne J N) :=
  canonical_pair _ _ (normalize_well_formed _ _ (Common.one_le_succ N))
    (normalize_well_formed _ _ (Common.one_le_succ N))

/-- `belowOne J N` is a canonical point of the inner disk of the nonprincipal tables. -/
theorem below_one_admitted (q o J N : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] canonical (belowOne J N) ⋏ bounded (belowOne J N) (innerNumerator J) (num 128) :=
  (vertex_source q o J (succ N) zero N zero hq ho (Common.one_le_succ N)
    (by ipra_le 31 * sl hN + 30) (by ipra_le 3 * 𝔞 N + 4) (zero_le _) (zero_le _)).andE₂.andE₂

/-- **The margin of a nonprincipal table at the real point `1 − 1/(N+1)`**, at every stage past
the clock: `|scheduled q o J k (belowOne J N)| ≥ 1/(8·denominator q)`. -/
theorem margin_below_one (q o J N k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (ho : Γ ⊢[PRAAx] lt o (count q)) (hN : Γ ⊢[PRAAx] le one N)
    (hfar : Γ ⊢[PRAAx] le (num 4*radiusDenominator q J) (succ N))
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex q J)) k) :
    Γ ⊢[PRAAx] lower (scheduled q o J k (belowOne J N)) one (num 8*denominator q) :=
  collar_scheduled q o J (belowOne J N) k hq ho (below_one_admitted q o J N hq ho hN)
    (below_one_near J N _
      (positive_product _ _ (Common.one_le_succ (num 3)) (radius_positive q J)) hfar) hk

/-- **The margin of the principal table at the real point `1 − 1/(N+1)`**, at the report stages:
`|source q J (reportSplitStage q J L + 1) (belowOne J N)| ≥ 2/(8q)`. -/
theorem principal_margin_below_one (q J L N : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hN : Γ ⊢[PRAAx] le one N)
    (hfar : Γ ⊢[PRAAx] le (CountedDiskPrincipalUniformPole.denominator q J) (succ N)) :
    Γ ⊢[PRAAx] lower (evaluate (PrincipalTaylorSplit.source q J (succ (reportSplitStage q J L)))
      (belowOne J N)) two (num 8*q) :=
  CountedDiskPrincipalUniformPole.stored_lower q J L (belowOne J N) hq hL
    (centered_vertex_three_eighths_gap J (succ N) zero N zero (Common.one_le_succ N)
      (by ipra_le sl hN) (by ipra_le 3 * 𝔞 N + 4) (zero_le _) (zero_le _))
    (below_one_canonical J N)
    (below_one_near J N _
      (positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) hq)
        (Common.one_le_succ _)) hfar)

/-! ### The product over the characters -/

/-- The value `scheduled q o J k w` at the ordinal `var 0`, the parameters `(q, (J, (k, w)))` packed
in `var 1` (`PrimeWindowTowerCharactersSum.quotientData`). -/
def valueBody : PTm 2 :=
  scheduled (fstT (var 1)) (var 0) (fstT (sndT (var 1))) (fstT (sndT (sndT (var 1))))
    (sndT (sndT (sndT (var 1))))

theorem value_body_at (o q J k w : PTm n) :
    Γ ⊢[PRAAx] inst2 valueBody o (quotientData q J k w) ≐ scheduled q o J k w := by
  let y := quotientData q J k w
  change Γ ⊢[PRAAx] Syn.subst ![o, y] valueBody ≐ _
  simp only [valueBody, subst_scheduled, subst_fstT, subst_sndT, Syn.subst_var,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  have e₁ : Γ ⊢[PRAAx] fstT y ≐ q := fst_pair _ _
  have r₁ : Γ ⊢[PRAAx] sndT y ≐ pairT J (pairT k w) := snd_pair _ _
  have r₂ : Γ ⊢[PRAAx] sndT (sndT y) ≐ pairT k w := (congrSnd r₁).eqTrans (snd_pair _ _)
  ipra_congr (scheduled (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5)
    with [e₁, .eqRefl o, (congrFst r₁).eqTrans (fst_pair _ _),
      (congrFst r₂).eqTrans (fst_pair _ _), (congrSnd r₂).eqTrans (snd_pair _ _)]
    using [subst_scheduled]

/-- **The product of the nonprincipal tables of the level `q` on the collar about `s = 1`**:
`|∏_{o < count q} scheduled q o J k w| ≥ 1/(8·denominator q)^(count q)`. -/
theorem untwisted_product_lower (q J w k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hw : Γ ⊢[PRAAx] canonical w ⋏ bounded w (innerNumerator J) (num 128))
    (near : Γ ⊢[PRAAx] distanceBounded w (centeredVertex J one zero one zero) one
      (num 4*radiusDenominator q J))
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex q J)) k) :
    Γ ⊢[PRAAx] lower (qprod valueBody (count q) (quotientData q J k w)) one
      (pw (num 8*denominator q) (count q)) :=
  product_lower_of_witness valueBody (count q) (quotientData q J k w) (num 8*denominator q)
    (positive_product _ _ (Common.one_le_succ (num 7)) (denominator_positive q))
    (lower_congr (value_body_at _ q J k w).eqSymm (.eqRefl _) (.eqRefl _)
      (collar_scheduled q _ J w k hq.wk Prf.hyp0 hw.wk near.wk hk.wk))

/-- **The product over all characters modulo `q` at the real point `1 − 1/(N+1)`**: the product of
the nonprincipal tables of stage `k` and of the principal table of the report stage has absolute
value at least `2/((8·denominator q)^(count q)·8q)`. -/
theorem margin_below_one_product (q J L N k : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) (hN : Γ ⊢[PRAAx] le one N)
    (hfar : Γ ⊢[PRAAx] le (num 4*radiusDenominator q J) (succ N))
    (hfarP : Γ ⊢[PRAAx] le (CountedDiskPrincipalUniformPole.denominator q J) (succ N))
    (hk : Γ ⊢[PRAAx] le (clock (marginIndex q J)) k) :
    Γ ⊢[PRAAx] lower
      (qmul (qprod valueBody (count q) (quotientData q J k (belowOne J N)))
        (evaluate (PrincipalTaylorSplit.source q J (succ (reportSplitStage q J L))) (belowOne J N)))
      (one*two) (pw (num 8*denominator q) (count q)*(num 8*q)) := by
  have hB : Γ ⊢[PRAAx] le one (num 8*denominator q) :=
    positive_product _ _ (Common.one_le_succ (num 7)) (denominator_positive q)
  have inner : Γ ⊢[PRAAx] canonical (belowOne J N) ⋏
      bounded (belowOne J N) (innerNumerator J) (num 128) :=
    .andI (below_one_canonical J N)
      (RetainedReportVertexAgreement.equivalent_inner_radius J _
        (RightGridVertexTranslation.centered_vertex_inner_disk J (succ N) zero N zero
          (Common.one_le_succ N) (by ipra_le 31 * sl hN + 30) (by ipra_le 3 * 𝔞 N + 4)
          (zero_le _) (zero_le _)))
  exact product_lower _ _ _ _ _ _ (pw_one_le hB (count q))
    (positive_product _ _ (Common.one_le_succ (num 7)) hq)
    (untwisted_product_lower q J (belowOne J N) k hq inner
      (below_one_near J N _
        (positive_product _ _ (Common.one_le_succ (num 3)) (radius_positive q J)) hfar) hk)
    (principal_margin_below_one q J L N hq hL hN hfarP)

#print axioms collar_scheduled
#print axioms margin_below_one
#print axioms principal_margin_below_one
#print axioms margin_below_one_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.KappaLinkCollar
