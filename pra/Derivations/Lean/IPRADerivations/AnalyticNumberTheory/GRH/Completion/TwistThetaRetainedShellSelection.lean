import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedVertexSelection

/-! Apply the single retained vertex derivation inside the original
candidate and net binders. The largest width pays one common detector
precision, one observation clock and one table stage for every shell. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedShellSelection

open_ipra
open ChangedLevelGridMesh (subst_centeredVertex)
open PrincipalRightGridFormula (denominatorT firstT subst_denominatorT subst_firstT)
open TwistChoiceSelection (subst_candidateBit)
open TwistThetaEulerObservation (clock)
open TwistThetaFixedMargin (marginAtWidth subst_marginAtWidth)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaLocalPrimitiveReports (stage_width_mono)
open TwistThetaOrdinaryBoundaryClosure (subst_selectorData)
open TwistThetaOrdinaryReportSchedule (startingWidth subst_startingWidth subst_factorHeight
  report_mesh_gain report_mesh_bounds shell_row_bounds shell_common_schedules)
open TwistThetaOrdinaryReportVertex (targetDenominator offsetNumerator)
open TwistThetaPrincipalEulerRow (subst_clock)
open TwistThetaRetainedCompactSchedule (detectorBits subst_detectorBits)
open TwistThetaRetainedReportNet (column interior subst_column subst_interior)
open TwistThetaRetainedReportRows (subst_retained)
open TwistThetaRetainedReportShell (candidates shells subst_candidates)
open TwistThetaRetainedVertexSelection (Vertex ready subst_ready retained_at detector_mono)
open TwistThetaWidthAnnulus (widthAt subst_widthAt subst_primeCutoff)
open TwistThetaWidthRefinedScores (widthPrecision subst_widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem column_of_vertex (vertex : Vertex) (q a P k V s p z H J ks S i : PTm n)
    (prepared : Γ ⊢[PRAAx] ready q a P k V s p z H J ks) (hS : Γ ⊢[PRAAx] le one S)
    (left : Γ ⊢[PRAAx] le S (two*i)) (right : Γ ⊢[PRAAx] le i (two*S))
    (gain : Γ ⊢[PRAAx] le (num 9*targetDenominator S) (k*offsetNumerator S i)) :
    Γ ⊢[PRAAx] column q P J ks S H i (marginAtWidth q V (factorHeight H)) := by
  unfold column
  ipra_enter [hj] with [prepared, hS, left, right, gain] using [subst_ready, subst_retained,
    subst_centeredVertex, subst_marginAtWidth, subst_factorHeight, targetDenominator, offsetNumerator]
  ipra_scope j sh Δ shifting [q, a, P, k, V, s, p, z, H, J, ks, S, i]
  exact retained_at vertex q' a' P' k' V' s' p' z' H' J' ks' S' i' j prepared hS left right gain hj

theorem interior_of_vertex (vertex : Vertex) (q a P k V s p z H J ks Q L B : PTm n)
    (prepared : Γ ⊢[PRAAx] ready q a P k V s p z H J ks)
    (gain : Γ ⊢[PRAAx] le (num 144*L) k)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] interior q P J ks (denominatorT Q L H B) H (firstT Q L H B)
      (marginAtWidth q V (factorHeight H)) := by
  have hS := (report_mesh_bounds Q L H B hQ hL hB).andE₁
  unfold TwistThetaRetainedReportNet.interior
  ipra_enter [early, right] with [prepared, hS, gain] using [subst_ready, subst_column,
    subst_marginAtWidth, subst_factorHeight, subst_denominatorT, subst_firstT]
  ipra_scope i sh Δ shifting [q, a, P, k, V, s, p, z, H, J, ks, Q, L, B]
  ipra_rcases report_mesh_gain Q' L' H' B' k' i early gain as ⟨left, offset⟩
  exact column_of_vertex vertex q' a' P' k' V' s' p' z' H' J' ks' (denominatorT Q' L' H' B') i
    prepared hS left right offset

theorem candidates_of_vertex (vertex : Vertex) (q a k W i s p z H J ks Q L B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (start : Γ ⊢[PRAAx] le (startingWidth q k H) W) (gain : Γ ⊢[PRAAx] le (num 144*L) k)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let V := widthAt W (succ i)
    (Γ ⊢[PRAAx] le (detectorBits (pw (q*V) k)) s) →
    (Γ ⊢[PRAAx] le (widthPrecision q k V) p) →
    (Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q V (factorHeight H))) (succ ks)) →
    (Γ ⊢[PRAAx] candidates q a k V s p z H J ks Q L B) := by
  intro V bits clock₀ stage
  unfold candidates
  ipra_enter [inside, candidate, off] with [hq, hk, start, gain, hQ, hL, hB, hH, bits, clock₀, stage]
    using [V, subst_startingWidth, subst_widthAt, subst_detectorBits, subst_widthPrecision,
      subst_factorHeight, subst_clock, RetainedTaylorEvaluationName.subst_clock, subst_interior,
      subst_primeCutoff, subst_selectorData, subst_candidateBit, subst_inst2, subst_denominatorT,
      subst_firstT, subst_marginAtWidth]
  ipra_scope P sh Δ shifting [q, a, k, W, i, s, p, z, H, J, ks, Q, L, B]
  let U := widthAt W' (succ i')
  ipra_rcases shell_row_bounds q' k' H' W' i' hq start as ⟨hV, scheduled, hX, height, cap, threshold⟩
  have prepared : Δ ⊢[PRAAx] ready q' a' P k' U s' p' z' H' J' ks' := by
    unfold ready
    ipra_split! <;> assumption
  exact interior_of_vertex vertex q' a' P k' U s' p' z' H' J' ks' Q' L' B' prepared gain hQ hL hB

/-- The same precision at the largest width suffices for every
smaller candidate in the original geometric family. -/
theorem shells_of_vertex (vertex : Vertex) (q a k W N s z H J ks Q L B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (start : Γ ⊢[PRAAx] le (startingWidth q k H) W) (gain : Γ ⊢[PRAAx] le (num 144*L) k)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let U := widthAt W N
    (Γ ⊢[PRAAx] le (detectorBits (pw (q*U) k)) s) →
    (Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q U (factorHeight H))) (succ ks)) →
    (Γ ⊢[PRAAx] shells q a k W N s (widthPrecision q k U) z H J ks Q L B) := by
  intro U bits stage
  unfold shells
  ipra_enter [early] with [hq, hk, start, gain, hQ, hL, hB, hH, bits, stage] using
    [U, subst_startingWidth, subst_widthAt, subst_detectorBits, subst_widthPrecision, subst_candidates,
      subst_factorHeight, subst_clock, RetainedTaylorEvaluationName.subst_clock]
  ipra_scope i sh Δ shifting [q, a, k, W, N, s, z, H, J, ks, Q, L, B]
  let V := widthAt W' (succ i)
  let U' := widthAt W' N'
  have width : Δ ⊢[PRAAx] le V U' := mul_le_mul_left W' (pw_le_pw_exp Common.one_le_two early)
  have detector := le_trans (detector_mono (pw_le_pw k' (mul_le_mul_left q' width))) bits
  have clock₀ := (shell_common_schedules q' k' W' N' H' i (le_trans (by ipra_le!) hk) early).andE₁
  have later := le_trans (stage_width_mono q' V U' (factorHeight H') width) stage
  exact (candidates_of_vertex vertex q' a' k' W' i s' (widthPrecision q' k' U') z' H' J' ks' Q' L' B'
    hq hk start gain hQ hL hB hH) detector clock₀ later

#print axioms interior_of_vertex
#print axioms candidates_of_vertex
#print axioms shells_of_vertex

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedShellSelection
