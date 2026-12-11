import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionReportChoice
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinarySelectedRow

/-! The selected ordinary report bounds the twisted root sum at the
original query, using the exact stored address of its nearest vertex. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionReportRootSum

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open FarRightSums (twistedRoots)
open GaussianRationalHorner (canonical)
open GaussianRationalL1 (rawDen)
open GaussianRationalMetric (bounded)
open GaussianRationalRootLogDerivative (rootSum)
open GridCoverNearest (gridAbscissa)
open PrincipalRightGridFormula (denominatorT firstT)
open QuarticTaylorCoefficientProgram (anchor)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative)
open RetainedTaylorDegreeBudget (innerNumerator)
open RetainedTaylorUniformDerivativeBound (derivativeCap)
open TwistChoiceSelection (parameters candidateBit candidate_guards chosen)
open TwistThetaEulerSchedule (shellCount finalWidth finalCutoff final_cutoff_read)
open TwistThetaFixedMargin (marginAtWidth margin_positive)
open TwistThetaFixedNetChoice (netData)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaOrdinaryReportGrid (points)
open TwistThetaOrdinaryReportNet (pass_rows_at_vertex)
open TwistThetaOrdinaryReportSchedule (startingWidth)
open TwistThetaOrdinaryRoundedReport (roundedRow rounded_report_vertex)
open TwistThetaOrdinarySelectedRow (resolution referenceStage minimumSplitStage reference_stage_guards
  twisted_sum_at_rounded_row)
open TwistThetaWidthAnnulus (primeCutoff)
open TwistThetaWidthRefinedScores (widthPrecision)
open OrdinaryInvolutionFixedNet (eulerCutoff)
open OrdinaryInvolutionLogEulerRows (modulus residue)
open OrdinaryInvolutionModulusOneNet (test)
open OrdinaryInvolutionReportChoice (shellCompact choose_report_of_compact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The original compact comparisons supply a fixed passing report and
a bound for its chosen twisted root sum at the literal query. -/
theorem twisted_sum_of_compact (k W s z H J L pᵣ split query : PTm n)
    (hk : Γ ⊢[PRAAx] le (num 16) k) (gain : Γ ⊢[PRAAx] le (num 144*L) k)
    (ready : Γ ⊢[PRAAx] le (startingWidth modulus k H) W)
    (hL : Γ ⊢[PRAAx] le one L) (hH : Γ ⊢[PRAAx] le H (J+num 8))
    (hc : Γ ⊢[PRAAx] canonical query) (hz : Γ ⊢[PRAAx] bounded query (innerNumerator J) (num 128))
    (hza : Γ ⊢[PRAAx] bounded query (anchor J) one)
    (cut : Γ ⊢[PRAAx] le ((num 8*L+one)*rawDen query+(num 16*L)*realNegative query)
      ((num 16*L)*realPositive J query))
    (right : Γ ⊢[PRAAx] lt (realPositive J query) (two*rawDen query+realNegative query))
    (up : Γ ⊢[PRAAx] le (imagPositive query) (rawDen query*H+imagNegative query))
    (down : Γ ⊢[PRAAx] le (imagNegative query) (rawDen query*H+imagPositive query)) :
    let Z := eulerCutoff k W
    let U := finalWidth W Z
    let p₀ := widthPrecision modulus k U
    let C := marginAtWidth modulus U (factorHeight H)
    let D := finalCutoff modulus k W Z
    let R := resolution D J C
    let ks := referenceStage (modulus*U) H C
    let net := points J (denominatorT D L H R) H (firstT D L H R)
    let X := parameters modulus residue (netData J ks net C)
    let P := chosen test D X
    (Γ ⊢[PRAAx] shellCompact modulus residue k W (shellCount Z) s p₀ z H) →
    (Γ ⊢[PRAAx] le (minimumSplitStage ks C) split) →
    (Γ ⊢[PRAAx] le P D ⋏ (candidateBit P X ≐ one) ⋏
      bounded (rootSum (twistedRoots one P J split) (length (twistedRoots one P J split)) query)
        (two*derivativeCap D J*C+one) one) := by
  intro Z U p₀ C D R ks net X P comparisons later
  have hm : Γ ⊢[PRAAx] le one (modulus : PTm n) := by ipra_le! using [modulus]
  have hW : Γ ⊢[PRAAx] le one W := by ipra_le! with [ready] using [startingWidth]
  have hU : Γ ⊢[PRAAx] le one U := Common.one_le_mul _ _ hW (pw_one_le Common.one_le_two _)
  have cutoffPositive : Γ ⊢[PRAAx] le one (primeCutoff modulus k U) :=
    Common.one_le_mul _ _ (pw_one_le hm _) (pw_one_le hU _)
  have hD : Γ ⊢[PRAAx] le one D := le_congr (.eqRefl _) (final_cutoff_read modulus k W Z).eqSymm cutoffPositive
  have hR : Γ ⊢[PRAAx] le one R := Common.one_le_succ _
  have hC := margin_positive (Γ := Γ) modulus U (factorHeight H)
  ipra_rcases reference_stage_guards (modulus*U) H C as ⟨stage, phase, _⟩
  ipra_rcases (choose_report_of_compact k W s z H J ks D L R pᵣ hk gain ready hD hL hR hH)
    stage comparisons as ⟨inRange, candidate, passes⟩
  ipra_rcases candidate_guards P modulus residue (netData J ks net C) candidate as ⟨prime, _, _, odd, _⟩
  let S := denominatorT D L H R
  let i := gridAbscissa J S query
  let j := roundedRow S H query
  ipra_rcases rounded_report_vertex D L H R J query hD hL hR hH hc cut right up down as
    ⟨left, rightVertex, ordinate, _, _, _, _⟩
  have row := pass_rows_at_vertex P J ks S H (firstT D L H R) C i j left rightVertex ordinate passes
  have bound := (twisted_sum_at_rounded_row P D L H J C ks split query prime odd hD hL inRange hC hH later
    phase hc hz hza cut right up down) row
  exact .andI inRange (.andI candidate bound)

#print axioms twisted_sum_of_compact

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionReportRootSum
