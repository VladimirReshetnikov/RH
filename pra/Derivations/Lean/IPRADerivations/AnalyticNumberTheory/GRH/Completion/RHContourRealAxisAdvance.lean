import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealAxisClocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealAxisGeometry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealAxisStep
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealLeftMargin

/-! The next determinant margin uses the observed slope up to one
and the direct uniform floor on the right of one. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAxisAdvance

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalReciprocal (bound_congr)
open MarginStepInduction (allBelow marginAt)
open RealSegmentMargin (positivityStage)
open RHContourRealAxisClocks (rightClocks)
open RHContourRealCentre (centres denominator index)
open RHContourRealMeshApart (guards det numProgram denProgram)
open RHContourRealPath (steps)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem at_stage (q J k kp a D Gn B Ek S W E H : PTm 1)
    (C L s i t U x : PTm n) :
    let ctr := centres J W E H
    let w := inst1 W x
    let e := inst1 E x
    let h := inst1 H x
    let b := denominator w e h
    let T := steps w C e h
    (Γ ⊢[PRAAx] guards q J k kp a D Gn B Ek S x T t U) →
    (Γ ⊢[PRAAx] rightClocks (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x) (inst1 a x) (inst1 D x) L s) →
    (Γ ⊢[PRAAx] le one w) → (Γ ⊢[PRAAx] le one e) → (Γ ⊢[PRAAx] le one h) →
    (Γ ⊢[PRAAx] le C e) → (Γ ⊢[PRAAx] le e (two*C+one)) →
    (Γ ⊢[PRAAx] inst1 S x ≐ b) →
    (Γ ⊢[PRAAx] le (num 32) (inst1 S x)) →
    (Γ ⊢[PRAAx] lt i T) →
    (Γ ⊢[PRAAx] le (monus (index w e h) i) b ⟶ positivityStage ctr (inst1 q x)
      (inst1 J x) (inst1 k x) (inst1 kp x) (radiusPoint one b) (inst1 Gn x) (inst1 S x) i x) →
    (Γ ⊢[PRAAx] allBelow (det q J k kp ctr) (numProgram q J a D Gn B Ek S)
      (denProgram D Ek S) i x) →
    (Γ ⊢[PRAAx] marginAt (det q J k kp ctr) (numProgram q J a D Gn B Ek S)
      (denProgram D Ek S) (succ i) x) := by
  intro ctr w e h b T mesh right hW hE hH hC half read hS hi left prior
  have hq := mesh.andE₁
  have hS₁ : Γ ⊢[PRAAx] le one (inst1 S x) := le_trans (by ipra_pos) hS
  have hb := le_congr (.eqRefl _) read hS₁
  have stepSize := bound_congr (.eqRefl (radiusPoint one b)) (.eqRefl _) read.eqSymm (radius_bounded one b hb)
  refine .orE (lt_or_le b (monus (index w e h) i)) ?_ ?_
  · ipra_branch far with [right,mesh]
    unfold rightClocks at right
    ipra_rcases right as ⟨hL,hkp,hFloor,hClock,hs,hRetained,hPrincipal⟩
    exact RHContourRealAxisStep.margin q J k kp a D Gn B Ek S W E H L s (succ i) x
      (Common.one_le_of_pos hq.wk) hL hW.wk hE.wk hH.wk mesh.andE₂.andE₂.andE₂.andE₁
      hS₁.wk mesh.andE₂.andE₂.andE₂.andE₂.andE₁ hkp hFloor hClock hs hRetained hPrincipal
      (RHContourRealAxisStep.right_side w C e h i hE.wk hC.wk hi.wk far)
  · ipra_branch near with [mesh,prior,hi,left,hq,hS,stepSize,hW,hE,hH,hC,half]
    have geometry := RHContourRealAxisGeometry.at_stage q J k kp W E H C i x hq hW hE hH hC half hi
    exact RHContourRealLeftMargin.advance q J k kp a D Gn B Ek S ctr (radiusPoint one b) T t U i x
      mesh hi hS stepSize geometry.andE₁ geometry.andE₂ (left.impE near) prior

#print axioms at_stage

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAxisAdvance
