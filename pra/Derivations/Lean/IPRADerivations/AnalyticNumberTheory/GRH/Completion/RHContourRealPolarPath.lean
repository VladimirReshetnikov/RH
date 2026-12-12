import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealReportTerminal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealMeshApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealCorrectedRules

/-! The geometric inputs to the joint induction. The root margin
at the current centre suffices for clearance there, and the exact
half-step is independent of the two root lists. -/

set_option autoImplicit false
set_option maxHeartbeats 300000
set_option maxRecDepth 3800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealPolarPath

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (append subst_append)
open FarRightSums (untwistedRoots twistedRoots)
open MarginStepInduction (allBelow)
open PoleSumChart (polarApart)
open RHContourChartPoles (pole)
open RHContourRealCentre (point point_at centres denominator direction step)
open RHContourRealMeshApart (guards det numProgram denProgram mesh vertex)
open RHContourRealPath (steps)
open RHContourRealReportBand (report)
open RHContourRealReportTerminal (polar)
open TwistThetaReportClearance (scale)
open VerticalSchemaApart (sepDen)
open WeightedContourRH (chartOrigin)

variable {n : ℕ} {Γ : List (Fm PTm n)} (J W C E H : PTm 1)

def duration (x : PTm n) := steps (inst1 W x) (inst1 C x) (inst1 E x) (inst1 H x)

ipra_subst duration

theorem read_direction (x : PTm n) :
    inst1 (direction W E H) x = direction (inst1 W x) (inst1 E x) (inst1 H x) := by
  simp [inst1,direction,GaussianRationalMetric.subst_qnegative,
    GaussianDominantPairAlgebra.subst_radiusPoint,RHContourRealPath.subst_scale]

theorem shifts (x : PTm n)
    (hW : Γ ⊢[PRAAx] le one (inst1 W x)) (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (hH : Γ ⊢[PRAAx] le one (inst1 H x)) (hC : Γ ⊢[PRAAx] le (inst1 C x) (inst1 E x)) :
    Γ ⊢[PRAAx] RHContourRealCorrectedRules.shifts (direction W E H) (centres J W E H)
      (duration W C E H x) x := by
  unfold RHContourRealCorrectedRules.shifts
  ipra_enter [hi] with [hW,hE,hH,hC] using [subst_duration]
  ipra_scope i sh Δ shifting [x]
  simp only [point_at,read_direction]
  exact step (inst1 J x') (inst1 W x') (inst1 C x') (inst1 E x') (inst1 H x') i hW hE hH hC hi

variable (q d k kp a D Gn B Ek : PTm 1)

def ready (x Q L H₀ B₀ ks t U F : PTm n) :=
  let w := inst1 W x
  let e := inst1 E x
  let h := inst1 H x
  let c := inst1 C x
  let Z := scale (inst1 q x) (inst1 d x) (inst1 J x) B₀
  le one w ⋏ le one e ⋏ le one h ⋏ le c e ⋏ le e (two*c+one) ⋏
  le ((num 8*L+one)*(two*e)) ((num 16*L)*(two*c+one)) ⋏
  le (two*Z) w ⋏ le (two*Z) F ⋏ le (two*e) F ⋏
  le (sepDen (inst1 q x) (inst1 J x) (inst1 D x) (inst1 Gn x) U) F ⋏
  report (inst1 q x) (inst1 d x) Q (inst1 J x) L H₀ B₀ ks (inst1 k x) ⋏
  guards q J k kp a D Gn B Ek (denominator W E H) x (duration W C E H x) t U

ipra_subst ready [RHContourRealReportBand.subst_report,RHContourRealMeshApart.subst_guards,TwistThetaReportSeparation.subst_scale,VerticalSchemaApart.subst_sepDen]


private theorem read_pole (x : PTm n) :
    inst1 (pole J C E) x = pole (inst1 J x) (inst1 C x) (inst1 E x) := by
  simp [inst1,pole,RetainedHorizontalContourGeometry.subst_centered]

private theorem read_origin (x : PTm n) :
    inst1 (chartOrigin J) x = chartOrigin (inst1 J x) := by
  simp [inst1,WeightedContourRH.subst_chartOrigin]

private theorem read_regular (x : PTm n) :
    inst1 (append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)) x =
      append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
        (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x)) := by
  simp [inst1,subst_append,RealSegmentMargin.subst_untwistedRoots,PrincipalTaylorSplit.subst_roots]

private theorem read_twisted (x : PTm n) :
    inst1 (twistedRoots q d J k) x =
      twistedRoots (inst1 q x) (inst1 d x) (inst1 J x) (inst1 k x) := by
  simp [inst1,SegmentPositivityTwisted.subst_twistedRoots]

theorem here (x Q L H₀ B₀ ks t U F i : PTm n)
    (paid : Γ ⊢[PRAAx] ready J W C E H q d k kp a D Gn B Ek x Q L H₀ B₀ ks t U F)
    (hi : Γ ⊢[PRAAx] le i (duration W C E H x)) :
    let S := denominator W E H
    let c := centres J W E H
    let R := append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)
    (Γ ⊢[PRAAx] allBelow (det q J k kp c) (numProgram q J a D Gn B Ek S)
      (denProgram D Ek S) i x) →
    (Γ ⊢[PRAAx] polarApart (inst1 (pole J C E) x) (inst1 (chartOrigin J) x)
      (inst1 R x) (inst1 (twistedRoots q d J k) x) (inst2 c i x) one F) := by
  intro S c R below
  simp only [ready] at paid
  ipra_rcases paid as ⟨hW,hE,hH,hC,half,cut,room,wide,origin,sep,src,margin⟩
  have reg := mesh q J k kp a D Gn B Ek S c x (duration W C E H x) t U F i i margin sep
    (le_refl _) hi (by
      simp only [c,point_at]
      exact vertex (inst1 J x) (inst1 W x) (inst1 C x) (inst1 E x) (inst1 H x) i
        hW hE hH hC half hi) below
  simp only [c,point_at] at reg ⊢
  simp only [R,read_pole,read_origin,read_regular,read_twisted]
  exact polar (inst1 q x) (inst1 d x) Q (inst1 J x) L H₀ B₀ ks (inst1 k x)
    (inst1 W x) (inst1 C x) (inst1 E x) (inst1 H x) i F _ src hW hE hH hC cut hi room wide origin reg

theorem clearance (x Q L H₀ B₀ ks t U F : PTm n)
    (paid : Γ ⊢[PRAAx] ready J W C E H q d k kp a D Gn B Ek x Q L H₀ B₀ ks t U F) :
    let S := denominator W E H
    let c := centres J W E H
    let R := append (untwistedRoots q J k) (PrincipalTaylorSplit.roots q J kp)
    Γ ⊢[PRAAx] RHContourRealCorrectedRules.clearance (pole J C E) (chartOrigin J)
      R (twistedRoots q d J k) c (det q J k kp c) (numProgram q J a D Gn B Ek S)
      (denProgram D Ek S) (duration W C E H x) x F := by
  intro S c R
  unfold RHContourRealCorrectedRules.clearance
  ipra_enter [hi,below] with [paid] using [MarginStepInduction.subst_allBelow,subst_ready,subst_duration]
  ipra_scope i sh Δ shifting [x,Q,L,H₀,B₀,ks,t,U,F]
  exact here J W C E H q d k kp a D Gn B Ek x' Q' L' H₀' B₀' ks' t' U' F' i paid hi below

#print axioms shifts
#print axioms here
#print axioms clearance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealPolarPath
