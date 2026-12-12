import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealAxisRules
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealAxisSlope

/-! Read the original corrected Mellin observation on the unit
interval through the real-axis slope schema. -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
set_option maxRecDepth 3400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAxisObservation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (append length subst_append subst_length)
open FarRightSums (untwistedRoots)
open GaussianPositiveRealArithmetic (positiveTerms subst_positiveTerms)
open GaussianRationalMetric (bounded)
open GaussianRationalRootLogDerivative (rootSum subst_rootSum)
open RHContourChartPoles (pole)
open RHContourCorrectionPath (program guards subst_guards)
open RHContourRealAxisRules (unitSlope)
open RHContourRealAxisSlope (costAt)
open RHContourRealCentre (centres denominator index subst_denominator)
open RHContourRealClocks (largest subst_largest)
open RHContourRealCorrectedRules (clearance clearance_at subst_clearance)
open RHContourRealMeshApart (det numProgram denProgram)
open RHContourRealModelReference (anchor subst_anchor)
open RHContourRealPath (steps subst_steps)
open TubeMarksNodes (factorsApart subst_factorsApart)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def twistedCap (Rt : PTm 1) (ctr : PTm 2) (W E H : PTm 1) (T x M : PTm n) : Fm PTm n :=
  let y := Syn.shift x
  let w := inst1 W y
  let e := inst1 E y
  let h := inst1 H y
  let S := inst1 Rt y
  .all (lt (var 0) (Syn.shift T) ⟶
    le (monus (index w e h) (var 0)) (denominator w e h) ⟶
    bounded (rootSum S (length S) (inst2 ctr (var 0) y)) (Syn.shift M) one)

ipra_subst costAt [GeneratedExponentTables.subst_count]
ipra_subst RHContourMellinModel.normalizer [GeneratedExponentTables.subst_count,
  StandardGaussianFiniteFolds.naturalPoint,GaussianRationalHorner.subst_ofGaussian,
  ComplexLogarithmRemainder.subst_code,ZT.subst,ZT.ofNat]
ipra_subst RHContourChartPoles.pole [RetainedHorizontalContourGeometry.subst_centered]

theorem slope (K rb f r Ru Rt μ Q d q J k kp a D Gn B Ek S W E H : PTm 1)
    (g : PrimeRemainderDyadicLaplaceQuadrature.Grid) (c : PTm 1) (amplitude : PTm 2)
    (C P x A Bm F M V A0 AR Mt Mk : PTm n) :
    let ctr := centres J W E H
    let r₀ := inst1 r x
    let R := inst1 Ru x
    let R' := inst1 Rt x
    let w := inst1 W x
    let e := inst1 E x
    let h := inst1 H x
    let T := steps w C e h
    let Fdet := det q J k kp ctr
    let nμ := numProgram q J a D Gn B Ek S
    let dμ := denProgram D Ek S
    (Γ ⊢[PRAAx] guards K f r Ru Rt μ Q d g c T P x A Bm F M V A0 AR) →
    (Γ ⊢[PRAAx] positiveTerms amplitude (largest g c T P x) x) →
    (Γ ⊢[PRAAx] clearance rb r Ru Rt ctr Fdet nμ dμ T x F) →
    (Γ ⊢[PRAAx] factorsApart R (chartOne r₀) one F) →
    (Γ ⊢[PRAAx] factorsApart R' (chartOne r₀) one F) →
    (Γ ⊢[PRAAx] twistedCap Rt ctr W E H T x Mt) →
    (Γ ⊢[PRAAx] le one w) → (Γ ⊢[PRAAx] le one e) → (Γ ⊢[PRAAx] le one h) →
    (Γ ⊢[PRAAx] le C e) → (Γ ⊢[PRAAx] le e (two*C+one)) →
    (Γ ⊢[PRAAx] inst1 rb x ≐ pole (inst1 J x) C e) →
    (Γ ⊢[PRAAx] r₀ ≐ chartOrigin (inst1 J x)) →
    (Γ ⊢[PRAAx] inst1 f x ≐ RHContourMellinModel.normalizer (inst1 q x)) →
    (Γ ⊢[PRAAx] R ≐ append (untwistedRoots (inst1 q x) (inst1 J x) (inst1 k x))
      (PrincipalTaylorSplit.roots (inst1 q x) (inst1 J x) (inst1 kp x))) →
    (Γ ⊢[PRAAx] bounded (inst1 K x) Mk one) →
    (Γ ⊢[PRAAx] bounded (anchor (inst1 f x) r₀ R R') Mk one) →
    (Γ ⊢[PRAAx] le (costAt (inst1 q x) A Mk e Mt) (inst1 Gn x)) →
    (Γ ⊢[PRAAx] denominator w e h ≐ inst1 S x) →
    (Γ ⊢[PRAAx] unitSlope g c amplitude (program K rb f r Ru Rt μ Q d ctr)
      q J k kp Gn S W E H Fdet nμ dμ T P x) := by
  intro ctr r₀ R R' w e h T Fdet nμ dμ fixed nonneg apart farU farT twist
    hW hE hH hC half rbRead rRead fRead RRead hK hκ budget widthRead
  unfold unitSlope
  ipra_enter [hi,seen,prior,left] with [fixed,nonneg,apart,farU,farT,hW,hE,hH,hC,half,
    rbRead,rRead,fRead,RRead,hK,hκ,budget,widthRead]
    using [T,r₀,R,R',w,e,h,subst_steps,subst_guards,subst_positiveTerms,subst_largest,subst_clearance,
      subst_factorsApart,WeightedContourTables.subst_chartOne,subst_pole,
      WeightedContourRH.subst_chartOrigin,subst_normalizer,subst_append,
      RealSegmentMargin.subst_untwistedRoots,PrincipalTaylorSplit.subst_roots,subst_anchor,
      subst_costAt,subst_denominator]
  ipra_scope i sh Δ shifting [C,P,x,A,Bm,F,M,V,A0,AR,Mt,Mk]
  have sep := clearance_at rb r Ru Rt ctr Fdet nμ dμ _ x' F' i apart (le_of_lt hi) prior
  have twistHere : Δ ⊢[PRAAx] bounded (rootSum (inst1 Rt x') (length (inst1 Rt x'))
      (inst2 ctr i x')) Mt' one :=
    (twist.allOpen.wk.wk.wk.wk.impE
      (by simpa only [T,w,e,h,x',C',Syn.shift,subst_steps,subst_inst1] using hi)).impE left
  exact RHContourRealAxisSlope.at_node K rb f r Ru Rt μ Q d q J k kp W E H g c amplitude
    C' P' x' A' Bm' F' M' V' A0' AR' i Mt' _ _ Mk'
    fixed hi seen nonneg sep farU farT twistHere hW hE hH hC half left
    rbRead rRead fRead RRead hK hκ budget widthRead

#print axioms slope

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealAxisObservation
