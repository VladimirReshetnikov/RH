import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportVertex
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripInteriorRecovery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaWidthRefinedScores
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightGridFormula
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootScheduleOrder

/-! Pay the ordinary report guards for every detector shell from one
starting width and one choice of the common table and harmonic clocks. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryReportSchedule

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength)
open GaussianRootScheduleOrder (binary_length_mono)
open PrincipalRightGridFormula (denominatorT firstT)
open TwistChoiceCount (gammaExponent width)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaOrdinaryReportVertex (offsetNumerator targetDenominator)
open TwistThetaRightGammaUniformWindow (factorCap)
open TwistThetaStripInteriorRecovery (commonHarmonicClock recoveredIndex)
open TwistThetaStripInteriorSchedule (gainIndex)
open TwistThetaStripNormalizationSchedule (slopeIndex stripHeight)
open TwistThetaStripRightBoundary (harmonicClock)
open TwistThetaStripRightExponent (dyadicIndex)
open TwistThetaTableMargin (tableErrorDen)
open TwistThetaWidthAnnulus (widthAt primeCutoff)
open TwistThetaWidthRefinedScores (widthPrecision width_precision_monotone)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def startingWidth (q k H : PTm n) : PTm n :=
  width q k H+num 768+two*(k+one)*(num 12+num 9*H)+factorCap H+
    num 10*unit (gammaExponent (factorHeight H))

def tableStage (X H : PTm n) : PTm n :=
  RetainedTaylorEvaluationName.clock (binaryLength (tableErrorDen one X (factorHeight H)))

ipra_subst TwistThetaGammaStripChart.factorHeight [TwistThetaGammaStripChart.radius, TwistThetaGammaFloor.floorHeight,
  TwistThetaGammaPiScale.scaleDenominator, GaussianExponentialInverseSamples.disk, TwistThetaGammaPiScale.exponentRadius]

ipra_subst TwistThetaRightGammaUniformWindow.factorCap [TwistThetaGammaStripChart.radius,
  TwistThetaRightGammaUniformWindow.gammaCap, TwistThetaRightGammaUniformWindow.scaleCap,
  GaussianExponentialInverseSamples.disk, TwistThetaGammaPiScale.exponentRadius]

ipra_subst startingWidth [width, TwistChoiceCount.widthExponent, TwistChoiceCount.slack, TwistChoiceCount.meanConst,
  gammaExponent, unit, subst_factorHeight, subst_factorCap]

ipra_subst tableStage [RetainedTaylorEvaluationName.subst_clock, tableErrorDen, gammaExponent, subst_factorHeight]

/-- The bounded prime scan pays the literal analytic conductor at its shell. -/
theorem cutoff_fits_time (q k V : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le one k) :
    Γ ⊢[PRAAx] le (primeCutoff q k V) (pw (q*V) (two*k)) := by
  have positive := Common.one_le_mul two k Common.one_le_two hk
  have predBound : Γ ⊢[PRAAx] le (pred (two*k)) (two*k) :=
    le_congr (.eqRefl _) (Common.pos_of_one_le positive).eqSymm (le_succ_self _)
  exact le_congr (.eqRefl _) (by ipra_pow_eq)
    (mul_le_mul_right (pw V (two*k)) (pw_le_pw_exp hq predBound))

/-- One explicitly increased starting width pays all scalar row bounds
at every original detector shell. -/
theorem shell_row_bounds (q k H W i : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (ready : Γ ⊢[PRAAx] le (startingWidth q k H) W) :
    let V := widthAt W (succ i)
    let X := q*V
    Γ ⊢[PRAAx] le one V ⋏ le (width q k H) V ⋏ le (num 768) X ⋏
      le (two*(k+one)*(num 12+num 9*H)) X ⋏ le (factorCap H) X ⋏
      le (num 100*pw two (two*gammaExponent (factorHeight H))) (X*X) := by
  intro V X
  have base : Γ ⊢[PRAAx] le W V :=
    le_congr (Common.mul_one_right W) (.eqRefl _) (mul_le_mul_left W (pw_one_le Common.one_le_two (succ i)))
  have scale : Γ ⊢[PRAAx] le V X :=
    le_congr (one_mul V) (.eqRefl _) (mul_le_mul_right V hq)
  have grow := le_trans ready base
  have cost := le_trans grow scale
  have minW : Γ ⊢[PRAAx] le (num 768) V := by ipra_le! with [grow] using [startingWidth]
  have minX := le_trans minW scale
  have hV : Γ ⊢[PRAAx] le one V := le_trans (by ipra_le!) minW
  have detector : Γ ⊢[PRAAx] le (width q k H) V := by ipra_le! with [grow] using [startingWidth]
  have height : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*H)) X := by ipra_le! with [cost] using [startingWidth]
  have gammaCap : Γ ⊢[PRAAx] le (factorCap H) X := by ipra_le! with [cost] using [startingWidth]
  let e := gammaExponent (factorHeight H)
  have cap : Γ ⊢[PRAAx] le (num 10*unit e) X := by ipra_le! with [cost] using [startingWidth,e]
  have square := Common.mul_le_mul cap cap
  have factor : Γ ⊢[PRAAx] num 100*pw two (two*e) ≐ (num 10*unit e)*(num 10*unit e) :=
    (congrMul (.eqRefl _) (Common.pw_double two e)).eqTrans (by unfold unit; ipra_ring)
  exact .andI hV (.andI detector (.andI minX (.andI height (.andI gammaCap (le_congr factor.eqSymm (.eqRefl _) square)))))

private theorem table_stage_mono (X U H : PTm n) (h : Γ ⊢[PRAAx] le X U) :
    Γ ⊢[PRAAx] le (tableStage X H) (tableStage U H) := by
  have x := mul_le_mul_left one h
  have sq := Common.mul_le_mul x x
  have inner := add_le_add_right (num 3) sq
  let g := gammaExponent (factorHeight H)
  have den : Γ ⊢[PRAAx] le (tableErrorDen one X (factorHeight H)) (tableErrorDen one U (factorHeight H)) :=
    mul_le_mul_right (pw two (two*one)) (mul_le_mul_left (num 4*pw two g) inner)
  exact add_le_add_right (num 543) (binary_length_mono den)

private theorem strip_height_mono (X U k H : PTm n) (h : Γ ⊢[PRAAx] le X U) :
    Γ ⊢[PRAAx] le (stripHeight X k H) (stripHeight U k H) :=
  mul_le_mul_left _ (pw_le_pw (num 5) (pw_le_pw k h))

private theorem harmonic_clock_mono (X U k : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (h : Γ ⊢[PRAAx] le X U) :
    Γ ⊢[PRAAx] le (commonHarmonicClock X k) (commonHarmonicClock U k) := by
  have slope : Γ ⊢[PRAAx] le (slopeIndex X k) (slopeIndex U k) :=
    binary_length_mono (pw_le_pw (k+num 4) h)
  have gain : Γ ⊢[PRAAx] le (gainIndex X k) (gainIndex U k) :=
    Division.quo_mono (Common.pos_of_one_le hk) (mul_le_mul_left (num 6) slope)
  have recovered : Γ ⊢[PRAAx] le (recoveredIndex X k) (recoveredIndex U k) :=
    Order.monus_le_of_le_add (le_trans gain (Common.le_add_monus (gainIndex U k) (num 3)))
  have dyadic : Γ ⊢[PRAAx] le (dyadicIndex X k) (dyadicIndex U k) :=
    add_le_add_right (num 9) (mul_le_mul_left two slope)
  have clock {a b : PTm n} (h : Γ ⊢[PRAAx] le a b) :
      Γ ⊢[PRAAx] le (GaussianDyadicLogObservationOrder.clock a) (GaussianDyadicLogObservationOrder.clock b) :=
    mul_le_mul_left two (add_le_add_right one (add_le_add_left (num 4) (mul_le_mul_left two (Order.succ_le_succ h))))
  exact add_le_add₂ (clock dyadic) (clock (mul_le_mul_left two recovered))

/-- The last shell pays the detector clock, the height, the harmonic
clock and the finite report stage at every earlier local width. -/
theorem shell_common_schedules (q k W N H i : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (early : Γ ⊢[PRAAx] lt i N) :
    let V := widthAt W (succ i)
    let U := widthAt W N
    let X := q*V
    let X₀ := q*U
    Γ ⊢[PRAAx] le (widthPrecision q k V) (widthPrecision q k U) ⋏
      le (stripHeight X k H) (stripHeight X₀ k H) ⋏
      le (commonHarmonicClock X k) (commonHarmonicClock X₀ k) ⋏
      le (tableStage X H) (succ (tableStage X₀ H)) := by
  intro V U X X₀
  have width : Γ ⊢[PRAAx] le V U := mul_le_mul_left W (pw_le_pw_exp Common.one_le_two early)
  have scale := mul_le_mul_left q width
  exact .andI (width_precision_monotone q k V U width)
    (.andI (strip_height_mono X X₀ k H scale)
      (.andI (harmonic_clock_mono X X₀ k hk scale)
        (le_trans (table_stage_mono X X₀ H scale) (le_succ_self _))))

/-- The first column of the original report mesh lies at real
part 1/2+1/(16L). The detector exponent 144L pays the interior gain there
and at every later column. -/
theorem report_mesh_gain (q L H B k i : PTm n)
    (early : Γ ⊢[PRAAx] le (firstT q L H B) i) (enough : Γ ⊢[PRAAx] le (num 144*L) k) :
    let S := denominatorT q L H B
    Γ ⊢[PRAAx] le S (two*i) ⋏ le (num 9*targetDenominator S) (k*offsetNumerator S i) := by
  intro S
  let M := firstT q zero H B
  have after : Γ ⊢[PRAAx] le (S+two*M) (two*i) :=
    le_congr (by dsimp only [S,M,denominatorT,firstT]; ipra_ring) (.eqRefl _) (mul_le_mul_left two early)
  have left : Γ ⊢[PRAAx] le S (two*i) := le_trans (le_add_right _ _) after
  have read : Γ ⊢[PRAAx] S+offsetNumerator S i ≐ two*i := (eq_add_of_le left).eqSymm
  have useful : Γ ⊢[PRAAx] le (two*M) (offsetNumerator S i) :=
    le_of_add_le_add_right
      (le_congr (add_comm S (two*M)) (read.eqSymm.eqTrans (add_comm S (offsetNumerator S i))) after)
  have gain : Γ ⊢[PRAAx] le (num 9*targetDenominator S) (k*(two*M)) :=
    le_congr (by dsimp only [S,M,targetDenominator,denominatorT,firstT]; ipra_ring) (.eqRefl _)
      (mul_le_mul_right (two*M) enough)
  exact .andI left (le_trans gain (mul_le_mul_left k useful))

/-- The original grid has a positive denominator, and its first
column occurs no later than its last column. -/
theorem report_mesh_bounds (q L H B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hL : Γ ⊢[PRAAx] le one L) (hB : Γ ⊢[PRAAx] le one B) :
    let S := denominatorT q L H B
    Γ ⊢[PRAAx] le one S ⋏ le (firstT q L H B) (num 4*S) := by
  intro S
  have pos : Γ ⊢[PRAAx] le one S := by
    change Γ ⊢[PRAAx] le one ((num 8*B*(num 262144*q*pw (H+num 14) two))*(num 16*L))
    ipra_pos with [hq,hL,hB]
  have fit : Γ ⊢[PRAAx] le (num 8*L+one) (num 16*L) := by
    ipra_le sl hL + 7*sl (zero_le L) using ring
  have inside : Γ ⊢[PRAAx] le (firstT q L H B) S :=
    le_congr (by unfold firstT; ipra_ring) (by unfold S denominatorT firstT; ipra_ring)
      (mul_le_mul_left (firstT q zero H B) fit)
  exact .andI pos (le_trans inside (le_of_eq_add (d := num 3*S) (by ipra_ring)))

#print axioms shell_row_bounds
#print axioms shell_common_schedules
#print axioms report_mesh_gain
#print axioms report_mesh_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryReportSchedule
