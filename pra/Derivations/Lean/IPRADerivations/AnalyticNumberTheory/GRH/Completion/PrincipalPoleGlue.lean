import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrincipalPoleGerm
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerPrincipalColumn
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MellinTwistPrincipal
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.PolynomialFactors.GaussianRationalLinearProduct

/-!
# The principal germ at `s = 1` against the principal name right of one

Notation of `PrincipalPoleChart` and `PrincipalPoleGerm`: `c` is the coordinate of `s = 1` in the
evaluator chart of `J`, the germ `principalGerm q J u k` lives in the coordinate `w` with
`s = 1 + w/4`, and `4·principalGerm(w)` approximates the logarithmic derivative `P'/P(c + w/4)` of
the pole-corrected principal table `P = source q J (reportStage q J u)` on `|w| ≤ 1/E`,
`E = poleRoom q J`.

For a point `z` of the evaluator chart, `poleCoordinate J z = 4·(z - c)` is its germ coordinate;
`pole_coordinate_point`: `c + poleCoordinate J z / 4 = z` for canonical `z`. Proved here:

* `model_against_germ`: for canonical `z` whose germ coordinate `w` satisfies `|w| ≤ 1/E`, the
  model `principalModel q J K z = 1/(z - c) - P'/P(z)` of `PrimeWindowTowerPrincipalColumn`
  (`K = reportStage q J u`) is within `4/2^k` of

    `poleModel q J u k z = 1/(z - c) - 4·principalGerm q J u k (w)`.

* `vertex_coordinate_small`: a vertex `z = centeredVertex J b H a j` with `withinAxis b H a j N`
  and `4E ≤ N` has `|w| ≤ 1/E`.
* `principal_name_against_germ` (the gluing): at a vertex `s = a/b + i(j/b - H)` right of one in
  the collar of `s = 1` (all hypotheses of
  `PrimeWindowTowerPrincipalColumn.principal_column_at_vertex`, plus `4E ≤ N` and the three
  schedule inequalities of `PrincipalRightVaryingMomentName.prefix_against_name` for the name
  precision `r₀ ≤ s₀`), the Dirichlet name `principalName q a b j H s₀` of `-L'/L(s, χ₀)` is within

    `((1·(2^l 2^r) + e·2^{r₀})·2^k + 4·(2^{r₀}·(2^l 2^r))) / ((2^{r₀}·(2^l 2^r))·2^k)`

  of `poleModel q J u k z`, where `e` is the error numerator of `principal_column_at_vertex`. In
  words: right of one, `principalName - 1/(s - 1)` agrees with the continued germ
  `-4·principalGerm(4(s - 1))` up to the three errors `2^-r₀` (name against the Euler prefix),
  `e/(2^l 2^r)` (prefix against the Taylor model, `principal_column_at_vertex`) and `4/2^k` (model
  against the germ). So the two descriptions of the principal column glue on the overlap of the
  germ disk with the Dirichlet region.

Not proved here: every hypothesis of `principal_name_against_germ` is an explicit inequality
between explicit terms (the geometric conditions on the vertex, the stage and clock floors and
the four payment inequalities of `principal_column_at_vertex`, the cutoff `momentCutoff r₀ b 0 ≤
cutoff R t` and the clocks `momentClock r₀ b 0 ≤ p, K`). In particular the overlap is only where
`principal_column_at_vertex` applies: `H ≤ 8`, `a ≤ 3b`, a gap `a/b ≥ 1 + 1/R`, and distance at
least `1/g` from `1`; the germ disk `|s - 1| ≤ 1/(4E)` must meet that region (`4E ≤ N`), which is a
condition on the parameters, not a theorem here.
-/

set_option autoImplicit false
set_option maxHeartbeats 2400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPoleGlue

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianDyadicHyperbolaTail (thresholdAt)
open GaussianDyadicRowTail (cutoff)
open GaussianFastValueCut (distance_difference_same)
open GaussianRationalDistanceOrder (distance_congr distance_symmetric)
open GaussianRationalHorner (canonical canonical_pair evaluate positive_product qadd qmul qmul_canonical)
open GaussianRationalMetric (bounded distanceBounded qsub qsub_canonical)
open GaussianRationalPowerDifference (distance_refl_zero)
open GaussianRationalReciprocal (bound_congr bounded_product reciprocal)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalInvertibleNorm (qmul_roundtrip)
open RationalNormalForm (normalize_well_formed)
open LargeValueChain (logDeriv)
open PrimeRemainderPrincipalLogDerivative (reportStage)
open PrimeRemainderPrincipalPrefixStep (logHead)
open PrimeRemainderPrincipalRealDerivative (meshError)
open PrimeRemainderPrincipalRealLogDerivative (collarScale poleDenominator)
open PrincipalPrescribedCofinalComparison (length phaseFloor weightFloor)
open PrincipalRightUniformDerivative (derivativeCap)
open PrincipalRightVaryingMomentName (momentCutoff momentClock prefix_against_name)
open PrincipalRightVaryingMomentProduct (phaseClock)
open PrincipalRightVaryingMomentRetiming (eulerPrefix)
open PrincipalTaylorSplit (source)
open PrincipalTaylorStageAgreement (queryStage)
open QuadraticRightBoxGrid (centeredVertex)
open RawCharacterDyadicRate (gap)
open RetainedAxisGridDistance (withinAxis distance_to_axis)
open RetainedVaryingEulerCutoff (cutoffClocks)
open RetainedVaryingEulerLogTail (rate mass)
open PrimeWindowTowerPrincipalColumn (outsideAxis principalModel principal_column_at_vertex)
open PrimeWindowTowerPrincipalValue (tailCost witnessLength)
open MellinTwistPrincipal (principalName)
open PrincipalPoleChart (poleCentre poleScale four_positive pole_centre_canonical)
open PrincipalPoleGerm (poleRoom principalGerm principal_germ_at room_two)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-! ### The germ coordinate -/

/-- The germ coordinate `4·(z - c)` of a point `z` of the evaluator chart. -/
def poleCoordinate (J z : PTm n) : PTm n := qmul (radiusPoint (num 4) one) (qsub z (poleCentre J))

/-- The germ model `1/(z - c) - 4·principalGerm(4(z - c))`. -/
def poleModel (q J u k z : PTm n) : PTm n :=
  qsub (reciprocal (qsub z (poleCentre J)))
    (qmul (radiusPoint (num 4) one) (evaluate (principalGerm q J u k) (poleCoordinate J z)))

theorem pole_coordinate_point (J z : PTm n) (hz : Γ ⊢[PRAAx] canonical z) :
    Γ ⊢[PRAAx] qadd (poleCentre J) (qmul poleScale (poleCoordinate J z)) ≐ z :=
  (qadd_congr (.eqRefl _) (qmul_roundtrip _ _ _
      (GaussianRationalTravelScaling.inverse_radius (num 4) one four_positive (le_refl one))
      (qsub_canonical _ _))).eqTrans
    (GaussianRationalLinearProduct.add_sub_right _ _ hz)

/-- **The Taylor model against the germ.** -/
theorem model_against_germ (q J u k z : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hz : Γ ⊢[PRAAx] canonical z) (hw : Γ ⊢[PRAAx] bounded (poleCoordinate J z) one (poleRoom q J)) :
    Γ ⊢[PRAAx] distanceBounded (principalModel q J (reportStage q J u) z) (poleModel q J u k z)
      (num 4) (unit k) := by
  let P := source q J (reportStage q J u)
  let w := poleCoordinate J z
  have hU := unit_positive (Γ := Γ) k
  have g := principal_germ_at q J u k w hq (qmul_canonical _ _) hw
  have e : Γ ⊢[PRAAx] logDeriv P (qadd (poleCentre J) (qmul poleScale w)) ≐ logDeriv P z := by
    ipra_congr (LargeValueChain.logDeriv (var 0) (var 1) : PTm 2) with
      [.eqRefl P, pole_coordinate_point J z hz] using [LargeValueChain.subst_logDeriv]
  have g' := distance_congr e (.eqRefl _) (.eqRefl _) (.eqRefl _) g
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (distance_difference_same _ _ _ _ zero (num 4*one) _ hU
      (distance_refl_zero (reciprocal (qsub z (poleCentre J))) _ hU) g')

/-- A vertex in the collar `withinAxis … N` with `4E ≤ N` has germ coordinate in `|w| ≤ 1/E`. -/
theorem vertex_coordinate_small (q J S H i j N : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hS : Γ ⊢[PRAAx] le one S) (hNE : Γ ⊢[PRAAx] le (num 4*poleRoom q J) N)
    (near : Γ ⊢[PRAAx] withinAxis S H i j N) :
    Γ ⊢[PRAAx] bounded (poleCoordinate J (centeredVertex J S H i j)) one (poleRoom q J) := by
  have hE : Γ ⊢[PRAAx] le one (poleRoom q J) := le_trans Common.one_le_two (room_two q J hq)
  have hN : Γ ⊢[PRAAx] le one N := le_trans (positive_product _ _ four_positive hE) hNE
  have d := distance_to_axis J S H i j N hS hN near
  refine bounded_radius_mono _ _ _ _ _ (positive_product _ _ (le_refl one) hN) hE ?_
    (bounded_product _ _ (num 4) one one N (le_refl one) hN (radius_bounded (num 4) one (le_refl one)) d)
  exact le_congr (by ipra_ring) (by ipra_ring) hNE

/-! ### The gluing -/

/-- **The principal name against the germ, right of one.** -/
theorem principal_name_against_germ
    (q J u steps K p b H a j R t D B s l r N g r₀ s₀ k : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hb : Γ ⊢[PRAAx] le one b) (ha : Γ ⊢[PRAAx] lt b a)
    (h3 : Γ ⊢[PRAAx] le a (num 3*b)) (hj : Γ ⊢[PRAAx] le j (two*(b*H)))
    (hH : Γ ⊢[PRAAx] le H (num 8))
    (hR : Γ ⊢[PRAAx] le one R) (hgap : Γ ⊢[PRAAx] gap R a b)
    (hg : Γ ⊢[PRAAx] le one g) (apart : Γ ⊢[PRAAx] outsideAxis b H a j g)
    (hN : Γ ⊢[PRAAx] le (collarScale q J) N) (near : Γ ⊢[PRAAx] withinAxis b H a j N)
    (hNE : Γ ⊢[PRAAx] le (num 4*poleRoom q J) N)
    (hD : Γ ⊢[PRAAx] le one D) (hP : Γ ⊢[PRAAx] le (num 7) p)
    (hXB : Γ ⊢[PRAAx] le (cutoff R t) (unit B)) (hBD : Γ ⊢[PRAAx] le B D)
    (hls : Γ ⊢[PRAAx] le l s)
    (hu₀ : Γ ⊢[PRAAx] le (queryStage q J s a j (b*H)) u)
    (hu₁ : Γ ⊢[PRAAx] le (queryStage q J s (a*D+b) (j*D) ((b*D)*H)) u)
    (hshell : Γ ⊢[PRAAx] le (tailCost (one+one) R*unit s) (unit t))
    (hN₀ : Γ ⊢[PRAAx] le (cutoff R t) (length q J (witnessLength s q J a j (b*H)) steps))
    (hN₁ : Γ ⊢[PRAAx] le (cutoff R t)
      (length q J (witnessLength s q J (a*D+b) (j*D) ((b*D)*H)) steps))
    (hp₀ : Γ ⊢[PRAAx] le
      (phaseFloor q J (witnessLength s q J a j (b*H)) steps a b j (b*H) b) p)
    (hp₁ : Γ ⊢[PRAAx] le
      (phaseFloor q J (witnessLength s q J (a*D+b) (j*D) ((b*D)*H)) steps (a*D+b) (b*D) (j*D)
        ((b*D)*H) (b*D)) p)
    (hK₀ : Γ ⊢[PRAAx] le (weightFloor q J (witnessLength s q J a j (b*H)) p b) K)
    (hK₁ : Γ ⊢[PRAAx] le
      (weightFloor q J (witnessLength s q J (a*D+b) (j*D) ((b*D)*H)) p (b*D)) K)
    (hKstep : Γ ⊢[PRAAx] le (PrimeRemainderRealWeightStep.weightFloor p b D) K)
    (payValue : Γ ⊢[PRAAx] le ((D*(num 4+num 4))*unit l) (two*unit s))
    (payDelta : Γ ⊢[PRAAx] le
      ((num 34*(D*D)*cutoff R t+(two*((B*B)*unit p+num 14*(D*D)))*(one+B))*unit l)
      (two*(D*unit p)))
    (logPay : Γ ⊢[PRAAx] le ((two*B*(one+B))*unit l) D)
    (meshPay : Γ ⊢[PRAAx] le (meshError q J*unit l) D)
    (payFloor : Γ ⊢[PRAAx] le (num 4*(two*poleDenominator q)) (unit l))
    (hXe : Γ ⊢[PRAAx] le (thresholdAt (rate b zero) (mass b zero) (mass b zero) (unit r))
      (cutoff R t))
    (hpe : Γ ⊢[PRAAx] le (phaseClock r (cutoff R t)) p)
    (hKe : Γ ⊢[PRAAx] cutoffClocks (cutoff R t) K p a b j (b*H) b)
    (hrs : Γ ⊢[PRAAx] le r₀ s₀)
    (hXm : Γ ⊢[PRAAx] le (momentCutoff r₀ b zero) (cutoff R t))
    (hpm : Γ ⊢[PRAAx] le (momentClock r₀ b zero) p)
    (hKm : Γ ⊢[PRAAx] le (momentClock r₀ b zero) K) :
    let z := centeredVertex J b H a j
    let e := (num 12*(two*poleDenominator q)+
          derivativeCap q J*((two*poleDenominator q)*poleDenominator q*num 4))*unit r+
        ((two*poleDenominator q)*num 3)*unit l
    let V := unit l*unit r
    Γ ⊢[PRAAx] distanceBounded (principalName q a b j H s₀) (poleModel q J u k z)
      ((one*V+e*unit r₀)*unit k+num 4*(unit r₀*V)) ((unit r₀*V)*unit k) := by
  intro z e V
  have hz : Γ ⊢[PRAAx] canonical z :=
    canonical_pair _ _ (normalize_well_formed _ _ hb) (normalize_well_formed _ _ hb)
  have hV : Γ ⊢[PRAAx] le one V := positive_product _ _ (unit_positive l) (unit_positive r)
  have name := distance_symmetric _ _ _ _ (unit_positive r₀)
    (prefix_against_name r₀ s₀ q p K p a b j (b*H) b (cutoff R t) zero hb ha hb hrs hXm hpm hKm hpm)
  have column := principal_column_at_vertex q J u steps K p b H a j R t D B s l r N g hq hb ha h3 hj hH
    hR hgap hg apart hN near hD hP hXB hBD hls hu₀ hu₁ hshell hN₀ hN₁ hp₀ hp₁ hK₀ hK₁ hKstep payValue
    payDelta logPay meshPay payFloor hXe hpe hKe
  have germ := model_against_germ q J u k z hq hz (vertex_coordinate_small q J b H a j N hq hb hNE near)
  exact MellinBridgeClassSum.triangle (positive_product _ _ (unit_positive r₀) hV) (unit_positive k)
    (MellinBridgeClassSum.triangle (unit_positive r₀) hV name column) germ

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrincipalPoleGlue
