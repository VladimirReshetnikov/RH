import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealAxisAdvance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealCorrectedRules

/-! Schedule the two real-axis margin cases under the actual
observation and determinant prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 3000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAxisRules

open_ipra
open LeanProofs.IPRA.Analysis
open ActualScheduleClock (degreeProgram)
open FinitePolePilotIteration (stageObservation)
open GaussianDominantPairAlgebra (radiusPoint)
open MarginStepInduction (allBelow marginAt)
open OneBlockNodesStage (stageDemand stageK)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RealSegmentMargin (positivityStage)
open RHContourRealAxisClocks (rightClocks subst_rightClocks)
open RHContourRealCentre (centres denominator index subst_denominator)
open RHContourRealCorrectedRules (nextMargin)
open RHContourRealJointStep (weight argument windows)
open RHContourRealMeshApart (guards det numProgram denProgram subst_guards)
open RHContourRealPath (steps subst_steps)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable (g : Grid) (c : PTm 1) (amplitude : PTm 2)

def unitSlope (G : PTm 3) (q J k kp Gn S W E H : PTm 1)
    (μ δ ϕ : PTm 2) (T P x : PTm n) : Fm PTm n :=
  let y := Syn.shift x
  let w := inst1 W y
  let e := inst1 E y
  let h := inst1 H y
  let D := denominator w e h
  .all (lt (var 0) (Syn.shift T) ⟶
    stageObservation (weight g amplitude) (argument g) (windows g c) degreeProgram G (var 0)
      (ap3 (stageDemand g c) (var 0) (stageK g c (Syn.shift T) (Syn.shift P) (var 0) y) y) y ⟶
    allBelow μ δ ϕ (var 0) y ⟶
    le (monus (index w e h) (var 0)) D ⟶
    positivityStage (centres J W E H) (inst1 q y) (inst1 J y) (inst1 k y) (inst1 kp y)
      (radiusPoint one D) (inst1 Gn y) (inst1 S y) (var 0) y)

theorem of_unit_slope (G : PTm 3) (q J k kp a D Gn B Ek S W E H : PTm 1)
    (C L s t U P x : PTm n) :
    let ctr := centres J W E H
    let w := inst1 W x
    let e := inst1 E x
    let h := inst1 H x
    let b := denominator w e h
    let T := steps w C e h
    let F := det q J k kp ctr
    let μ := numProgram q J a D Gn B Ek S
    let δ := denProgram D Ek S
    (Γ ⊢[PRAAx] guards q J k kp a D Gn B Ek S x T t U) →
    (Γ ⊢[PRAAx] rightClocks (inst1 q x) (inst1 J x) (inst1 k x) (inst1 kp x) (inst1 a x) (inst1 D x) L s) →
    (Γ ⊢[PRAAx] le one w) → (Γ ⊢[PRAAx] le one e) → (Γ ⊢[PRAAx] le one h) →
    (Γ ⊢[PRAAx] le C e) → (Γ ⊢[PRAAx] le e (two*C+one)) →
    (Γ ⊢[PRAAx] inst1 S x ≐ b) →
    (Γ ⊢[PRAAx] le (num 32) (inst1 S x)) →
    (Γ ⊢[PRAAx] unitSlope g c amplitude G q J k kp Gn S W E H F μ δ T P x) →
    (Γ ⊢[PRAAx] nextMargin g c amplitude G F μ δ T P x) := by
  intro ctr w e h b T F μ δ mesh right hW hE hH hC half read hS weighted
  unfold nextMargin
  ipra_enter [hi,seen,prior] with [mesh,right,hW,hE,hH,hC,half,read,hS]
    using [T,w,e,h,b,subst_guards,subst_rightClocks,subst_denominator,subst_steps]
  ipra_scope i sh Δ shifting [C,L,s,t,U,x]
  let width := denominator (inst1 W x') (inst1 E x') (inst1 H x')
  have left : Δ ⊢[PRAAx] le (monus (index (inst1 W x') (inst1 E x') (inst1 H x')) i) width ⟶
      positivityStage ctr (inst1 q x') (inst1 J x') (inst1 k x') (inst1 kp x')
        (radiusPoint one width) (inst1 Gn x') (inst1 S x') i x' := by
    refine (((weighted.allOpen.wk.wk.wk.impE ?_).impE ?_).impE prior)
    · simpa only [T,w,e,h,x',C',Syn.shift,subst_steps,subst_inst1] using hi
    · simpa only [T,w,e,h,x',C',Syn.shift,subst_steps,subst_inst1] using seen
  exact RHContourRealAxisAdvance.at_stage q J k kp a D Gn B Ek S W E H C' L' s' i t' U' x'
    mesh right hW hE hH hC half read hS hi left prior

#print axioms of_unit_slope

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAxisRules
