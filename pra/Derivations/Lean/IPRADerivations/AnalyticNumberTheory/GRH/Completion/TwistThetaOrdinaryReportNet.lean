import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistAuditCertificate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportGrid
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightReportRow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryReportSchedule
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.LogicTactics

/-! The interior and farther-right row bounds certify one actual stored
ordinary report net at a fixed candidate and shell width. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryReportNet

open_ipra
open ChangedLevelGridMesh (subst_centeredVertex)
open GeneratedExponentTables (count subst_count)
open PrincipalRightGridFormula (denominatorT firstT subst_denominatorT subst_firstT)
open QuadraticRightBoxGrid (centeredVertex)
open TwistAuditCertificate (passNet)
open TwistAuditTransfer (passRows subst_passRows)
open TwistChoiceCount (gammaExponent)
open TwistChoiceSelection (parameters)
open TwistThetaFixedMargin (marginAtWidth subst_marginAtWidth)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaOrdinaryBoundaryClosure (subst_selectorData)
open TwistThetaOrdinaryLeftPrefix (cofinalCompactRows subst_cofinalCompactRows subst_precision subst_normClock)
open TwistThetaOrdinaryReportGrid (points entry_at at_vertex verticalSpan subst_points)
open TwistThetaOrdinaryReportRow (passing_cofinal_row_at_vertex)
open TwistThetaOrdinaryReportSchedule (tableStage subst_tableStage subst_factorCap subst_factorHeight
  report_mesh_gain report_mesh_bounds)
open TwistThetaOrdinaryRightReportRow (passing_right_row)
open TwistThetaPanelSchedule (precision)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaReciprocalDetectorClock (normClock)
open TwistThetaRightGammaUniformWindow (factorCap)
open TwistThetaStripInteriorRecovery (commonHarmonicClock)
open TwistThetaStripNormalizationSchedule (stripHeight)
open TwistThetaTruncationGrid (coefficientCutoff)
open TwistThetaWidthRefinedScores (widthPrecision subst_widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- One compact comparison pays all the vertices for this candidate at
this shell. The reflected clock also pays the original detector score. -/
def paidCompact (d q k V z H pLow pHigh aLow aHigh : PTm n) : Fm PTm n :=
  let X := q*V
  let t := pw X k
  let Y := stripHeight X k H
  let C := X*X+num 3
  le (widthPrecision q k V) pHigh ⋏
    le (precision (coefficientCutoff t) (normClock t (num 64))) pHigh ⋏
    cofinalCompactRows d t z Y C pLow pHigh aLow aHigh

ipra_subst gammaExponent

ipra_subst paidCompact [subst_widthPrecision, subst_precision, subst_normClock,
  TwistThetaOrdinaryStoredSubstitution.subst_coefficientCutoff, subst_cofinalCompactRows]

private theorem passing_vertex
    (d q a k V s p₀ z H clock Y₀ J ks Q L B i j pLow pHigh aLow aHigh : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] le one V)
    (wide : Γ ⊢[PRAAx] le (num 768) (q*V)) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q k H) V)
    (heightRoom : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*H)) (q*V))
    (conductor : Γ ⊢[PRAAx] le (succ d) (pw (q*V) (two*k)))
    (cap : Γ ⊢[PRAAx] le (factorCap H) (q*V))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight H))) ((q*V)*(q*V)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k V) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q k V s p₀ z)) ≐ zero)
    (hp : Γ ⊢[PRAAx] le (commonHarmonicClock (q*V) k) clock)
    (hY : Γ ⊢[PRAAx] le (stripHeight (q*V) k H) Y₀)
    (stage : Γ ⊢[PRAAx] le (tableStage (q*V) H) (succ ks))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (gain : Γ ⊢[PRAAx] le (num 144*L) k)
    (first : Γ ⊢[PRAAx] le (firstT Q L H B) i)
    (paid : Γ ⊢[PRAAx] paidCompact d q k V z H pLow pHigh aLow aHigh) :
    let S := denominatorT Q L H B
    (Γ ⊢[PRAAx] le one S) → (Γ ⊢[PRAAx] le i (num 4*S)) →
    (Γ ⊢[PRAAx] le j (two*(S*H))) →
    (Γ ⊢[PRAAx] passRows one (succ d) J ks (centeredVertex J S H i j) (marginAtWidth one (q*V) (factorHeight H))) := by
  intro S hS hMax hj
  ipra_rcases report_mesh_gain Q L H B k i first gain as ⟨left, towardRight⟩
  unfold passRows
  ipra_enter [ho] with [prime, odd, hq, hV, wide, hk, scheduled, heightRoom, conductor, cap, threshold,
    clock₀, off, hp, hY, stage, hH, paid, hS, hMax, hj, left, towardRight]
    using [S, subst_denominatorT, TwistThetaOrdinaryReportVertex.targetDenominator,
      TwistThetaOrdinaryReportVertex.offsetNumerator, AnalyticNumberTheory.Fermat.subst_prime, subst_count, subst_marginAtWidth, subst_factorCap,
      subst_factorHeight, subst_gammaExponent, subst_widthPrecision, subst_selectorData, subst_inst2, subst_tableStage,
      subst_paidCompact, subst_centeredVertex]
  ipra_scope o sh _
  let S' := denominatorT (sh Q) (sh L) (sh H) (sh B)
  ipra_cases le_total (sh i) (two*S') as [interior, beyond]
    with [prime, odd, ho, hq, hV, wide, hk, scheduled, heightRoom, conductor, cap, threshold, clock₀, off,
      hp, hY, stage, hH, paid, hS, hMax, hj, left, towardRight]
  · unfold paidCompact at paid
    ipra_rcases paid as ⟨clockP, later, comparison⟩
    exact (passing_cofinal_row_at_vertex (sh d) o (sh q) (sh a) (sh k) (sh V) (sh s) (sh p₀)
      (sh pLow) (sh pHigh) (sh z) (sh H) (sh clock) (sh Y₀) (sh J) (sh ks) (S')
      (sh i) (sh j) (sh aLow) (sh aHigh) prime odd ho hq hV wide hk scheduled heightRoom conductor
      cap threshold clock₀ clockP off hp hY stage hS left interior towardRight hj hH) later comparison
  · exact passing_right_row (sh d) o (sh J) (sh ks) (sh q*sh V) (factorHeight (sh H))
      S' (sh H) (sh i) (sh j) prime odd ho hS beyond hMax hj hH stage

/-- Every stored report vertex has the literal modulus-one table margin. -/
theorem passing_report_net
    (d q a k V s p₀ z H clock Y₀ J ks Q L B pLow pHigh aLow aHigh : PTm n)
    (prime : Γ ⊢[PRAAx] Primes.prime (succ d)) (odd : Γ ⊢[PRAAx] par (succ d) ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) (hV : Γ ⊢[PRAAx] le one V)
    (wide : Γ ⊢[PRAAx] le (num 768) (q*V)) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (scheduled : Γ ⊢[PRAAx] le (TwistChoiceCount.width q k H) V)
    (heightRoom : Γ ⊢[PRAAx] le (two*(k+one)*(num 12+num 9*H)) (q*V))
    (conductor : Γ ⊢[PRAAx] le (succ d) (pw (q*V) (two*k)))
    (cap : Γ ⊢[PRAAx] le (factorCap H) (q*V))
    (threshold : Γ ⊢[PRAAx] le (num 100*pw two (two*gammaExponent (factorHeight H))) ((q*V)*(q*V)))
    (clock₀ : Γ ⊢[PRAAx] le (widthPrecision q k V) p₀)
    (off : Γ ⊢[PRAAx] inst2 selector (succ d) (parameters q a (selectorData q k V s p₀ z)) ≐ zero)
    (hp : Γ ⊢[PRAAx] le (commonHarmonicClock (q*V) k) clock)
    (hY : Γ ⊢[PRAAx] le (stripHeight (q*V) k H) Y₀)
    (stage : Γ ⊢[PRAAx] le (tableStage (q*V) H) (succ ks))
    (hH : Γ ⊢[PRAAx] le H (J+num 8)) (gain : Γ ⊢[PRAAx] le (num 144*L) k)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hB : Γ ⊢[PRAAx] le one B)
    (paid : Γ ⊢[PRAAx] paidCompact d q k V z H pLow pHigh aLow aHigh) :
    let S := denominatorT Q L H B
    let first := firstT Q L H B
    Γ ⊢[PRAAx] passNet one (succ d) J ks (points J S H first) (marginAtWidth one (q*V) (factorHeight H)) := by
  intro S first
  unfold passNet
  ipra_enter [hu] with [prime, odd, hq, hV, wide, hk, scheduled, heightRoom, conductor, cap, threshold,
    clock₀, off, hp, hY, stage, hH, gain, hQ, hL, hB, paid]
    using [S, first, AnalyticNumberTheory.Fermat.subst_prime, subst_marginAtWidth, subst_factorCap, subst_factorHeight,
      subst_widthPrecision, subst_selectorData, subst_inst2, subst_tableStage, subst_paidCompact, subst_points,
      subst_passRows, PrincipalRightGridFormula.subst_denominatorT, PrincipalRightGridFormula.subst_firstT]
  ipra_scope u sh Δ shifting [d, q, a, k, V, s, p₀, z, H, clock, Y₀, J, ks, Q, L, B, pLow, pHigh, aLow, aHigh]
  let S' := denominatorT Q' L' H' B'
  let first' := firstT Q' L' H' B'
  let span := TwistThetaOrdinaryReportGrid.horizontalSpan S' first'
  let i := first'+LeanProofs.IPRA.Analysis.RectangularGridIndex.column span u
  let j := LeanProofs.IPRA.Analysis.RectangularGridIndex.row span u
  ipra_rcases report_mesh_bounds Q' L' H' B' hQ hL hB as ⟨hS, fit⟩
  ipra_rcases entry_at J' S' H' first' u fit hu as ⟨point, left, right, ordinate⟩
  have rows := (passing_vertex d' q' a' k' V' s' p₀' z' H' clock' Y₀' J' ks' Q' L' B' i j
    pLow' pHigh' aLow' aHigh' prime odd hq hV wide hk scheduled heightRoom conductor cap threshold
    clock₀ off hp hY stage hH gain left paid) hS right ordinate
  ipra_transport rows with [point.eqSymm] using [subst_passRows]

/-- Read the stored table certificate at any actual vertex of the report grid. -/
theorem pass_rows_at_vertex {q : PTm n} (P J ks S H first M x y : PTm n)
    (left : Γ ⊢[PRAAx] le first x) (right : Γ ⊢[PRAAx] le x (num 4*S))
    (height : Γ ⊢[PRAAx] le y (verticalSpan S H))
    (passes : Γ ⊢[PRAAx] passNet q P J ks (points J S H first) M) :
    Γ ⊢[PRAAx] passRows q P J ks (centeredVertex J S H x y) M := by
  let u := LeanProofs.IPRA.Analysis.RectangularGridIndex.index (TwistThetaOrdinaryReportGrid.horizontalSpan S first)
    (monus x first) y
  ipra_rcases at_vertex J S H first x y left right height as ⟨live, exactPoint⟩
  ipra_specialize passes at u as rows with [live]
    using [passNet, subst_passRows, LeanProofs.IPRA.Foundations.MasterCertificate.subst_entry,
      LeanProofs.IPRA.Foundations.SequenceComposition.subst_length]
  ipra_transport rows with [exactPoint] using [subst_passRows]

#print axioms passing_report_net
#print axioms pass_rows_at_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryReportNet
