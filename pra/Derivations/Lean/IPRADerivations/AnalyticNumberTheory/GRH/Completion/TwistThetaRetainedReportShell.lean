import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRetainedReportNet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLocalPrimitiveReports

/-! The original fixed-net selector needs only the nonprincipal
interior estimates at each unmarked candidate of each shell. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedReportShell

open_ipra
open PrincipalRightGridFormula (denominatorT firstT subst_denominatorT subst_firstT)
open TwistChoiceSelection (parameters candidateBit)
open TwistThetaEulerObservation (clock)
open TwistThetaFixedMargin (marginAtWidth subst_marginAtWidth)
open TwistThetaFixedNetChoice (localNetUpTo localNets)
open TwistThetaGammaStripChart (factorHeight)
open TwistThetaLocalPrimitiveReports (stage_width_mono)
open TwistThetaOrdinaryBoundaryClosure (subst_selectorData)
open TwistThetaOrdinaryReportGrid (points subst_points)
open TwistThetaOrdinaryReportSchedule (startingWidth subst_startingWidth subst_factorHeight
  shell_row_bounds shell_common_schedules)
open TwistThetaPrimitiveCatalogueWidth (selector selectorData)
open TwistThetaPrincipalEulerRow (subst_clock)
open TwistThetaRetainedReportNet (interior subst_interior pass_net)
open TwistThetaWidthAnnulus (primeCutoff widthAt subst_primeCutoff subst_widthAt)
open TwistThetaWidthRefinedScores (widthPrecision subst_widthPrecision)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def candidates (q a k V s p z H J ks Q L B : PTm n) : Fm PTm n :=
  let sh (t : PTm n) := Syn.shift t
  let P : PTm (n+1) := var 0
  let y := parameters (sh q) (sh a) (selectorData (sh q) (sh k) (sh V) (sh s) (sh p) (sh z))
  .all (le P (primeCutoff (sh q) (sh k) (sh V)) ⟶
    (candidateBit P y ≐ one) ⟶ (inst2 selector P y ≐ zero) ⟶
    interior (sh q) P (sh J) (sh ks) (denominatorT (sh Q) (sh L) (sh H) (sh B)) (sh H)
      (firstT (sh Q) (sh L) (sh H) (sh B)) (marginAtWidth (sh q) (sh V) (factorHeight (sh H))))

ipra_subst candidates [subst_interior, subst_selectorData, subst_primeCutoff, subst_inst2,
  subst_denominatorT, subst_firstT, subst_marginAtWidth, subst_factorHeight, Syn.subst_shift, Syn.shift_subst]

def shells (q a k W N s p z H J ks Q L B : PTm n) : Fm PTm n :=
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  .all (lt i (sh N) ⟶ candidates (sh q) (sh a) (sh k) (widthAt (sh W) (succ i))
    (sh s) (sh p) (sh z) (sh H) (sh J) (sh ks) (sh Q) (sh L) (sh B))

ipra_subst shells [subst_candidates, subst_widthAt, Syn.subst_shift, Syn.shift_subst]

theorem at_shell (q a k W i s p z H J ks Q L B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (ready : Γ ⊢[PRAAx] le (startingWidth q k H) W) (gain : Γ ⊢[PRAAx] le (num 144*L) k)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let V := widthAt W (succ i)
    let net := points J (denominatorT Q L H B) H (firstT Q L H B)
    (Γ ⊢[PRAAx] le (widthPrecision q k V) p) →
    (Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q V (factorHeight H))) (succ ks)) →
    (Γ ⊢[PRAAx] candidates q a k V s p z H J ks Q L B) →
    (Γ ⊢[PRAAx] localNetUpTo q (primeCutoff q k V) (parameters q a (selectorData q k V s p z))
      J ks net (marginAtWidth q V (factorHeight H))) := by
  intro V net clock₀ stage estimates
  unfold localNetUpTo
  ipra_enter [inside, candidate, off] with [hq, hk, ready, gain, hQ, hL, hB, hH, clock₀, stage, estimates]
    using [V, net, subst_candidates, subst_startingWidth, subst_widthAt, subst_widthPrecision, subst_factorHeight,
      subst_clock, RetainedTaylorEvaluationName.subst_clock, subst_primeCutoff, subst_selectorData,
      subst_points, subst_denominatorT, subst_firstT, subst_marginAtWidth]
  ipra_scope P sh Δ shifting [q, a, k, W, i, s, p, z, H, J, ks, Q, L, B]
  ipra_rcases shell_row_bounds q' k' H' W' i' hq ready as ⟨hV, scheduled, hX, height, cap, threshold⟩
  ipra_specialize estimates at P as rows with [inside, candidate, off]
    using [candidates, subst_interior, subst_primeCutoff, subst_selectorData, subst_inst2,
      subst_denominatorT, subst_firstT, subst_marginAtWidth, subst_factorHeight, Syn.subst_shift, Syn.shift_subst, Syn.subst_subst]
  exact pass_net q' a' P k' (widthAt W' (succ i')) s' p' z' H' J' ks' Q' L' B'
    hq hV inside candidate off hX hk scheduled height cap threshold clock₀ stage hH gain hQ hL hB rows

theorem local_nets (q a k W N s z H J ks Q L B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le (num 16) k)
    (ready : Γ ⊢[PRAAx] le (startingWidth q k H) W) (gain : Γ ⊢[PRAAx] le (num 144*L) k)
    (hQ : Γ ⊢[PRAAx] le one Q) (hL : Γ ⊢[PRAAx] le one L)
    (hB : Γ ⊢[PRAAx] le one B) (hH : Γ ⊢[PRAAx] le H (J+num 8)) :
    let U := widthAt W N
    let p := widthPrecision q k U
    let net := points J (denominatorT Q L H B) H (firstT Q L H B)
    (Γ ⊢[PRAAx] le (RetainedTaylorEvaluationName.clock (clock q U (factorHeight H))) (succ ks)) →
    (Γ ⊢[PRAAx] shells q a k W N s p z H J ks Q L B) →
    (Γ ⊢[PRAAx] localNets q a k W N (factorHeight H) J ks net s p z) := by
  intro U p net stage reports
  unfold localNets
  ipra_enter [early] with [hq, hk, ready, gain, hQ, hL, hB, hH, stage, reports]
    using [U, p, net, subst_shells, subst_widthAt, subst_widthPrecision, subst_startingWidth, subst_factorHeight,
      subst_clock, RetainedTaylorEvaluationName.subst_clock, subst_points, subst_denominatorT, subst_firstT]
  ipra_scope i sh Δ shifting [q, a, k, W, N, s, z, H, J, ks, Q, L, B]
  let V := widthAt W' (succ i)
  let U' := widthAt W' N'
  have hk₁ : Δ ⊢[PRAAx] le one k' := le_trans (by ipra_le!) hk
  have precision := (shell_common_schedules q' k' W' N' H' i hk₁ early).andE₁
  have width : Δ ⊢[PRAAx] le V U' := mul_le_mul_left W' (pw_le_pw_exp Common.one_le_two early)
  have stageAt := le_trans (stage_width_mono q' V U' (factorHeight H') width) stage
  ipra_specialize reports at i as shell with [early]
    using [shells, subst_candidates, subst_widthAt, Syn.subst_shift, Syn.shift_subst, Syn.subst_subst]
  exact (at_shell q' a' k' W' i s' (widthPrecision q' k' U') z' H' J' ks' Q' L' B' hq hk ready gain hQ hL hB hH)
    precision stageAt shell

#print axioms at_shell
#print axioms local_nets

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaRetainedReportShell
