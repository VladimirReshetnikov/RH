import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRealCoefficientBounds
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionCorrectedRun
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionMarginBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionPolarPath
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionTwistedCap

/-! The ordinary request supplies the actual real continuation
rules. The slope uses a fixed coefficient radius before the mesh
and its clearance are chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit bounded_radius_mono_one)
open GaussianDominantPairAlgebra (radius_bounded)
open GaussianPositiveRealArithmetic (positiveTerms)
open GaussianRationalMetric (bounded)
open KappaLinkBound (kappaCap)
open OrdinaryInvolutionLogEulerRows (modulus)
open RationalGaussianEmbedding (axis)
open RHContourAnchorPayment (padding)
open RHContourChartPoles (pole)
open RHContourRealAnchor (minimum)
open RHContourRealAxisSlope (costAt)
open RHContourRealCentre (centres denominator direction)
open RHContourRealClocks (largest)
open RHContourRealJointStep (rules)
open RHContourRealMeshApart (numProgram denProgram)
open RHContourRealMeshPayment (stage Ek)
open RHContourRealModelReference (anchor)
open RHContourRealPath (scale)
open RHContourRealShares (signs natural_factor)
open RHContourTailMargin (tailCoefficient)
open TubeMarksNodes (factorsApart)
open VerticalSchemaApart (sepDen)
open WeightedContourRH (chartOrigin)

variable {Γ : List (Fm PTm 1)} (r : Request)

theorem real_rules (W h c P t m I A B F M A0 AR D₀ Gn : PTm 1)
    (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hW : Γ ⊢[PRAAx] le one W)
    (late : Γ ⊢[PRAAx] le r.frame.r.split t)
    (base : Γ ⊢[PRAAx] le (RHContourRealRightProduct.denominator modulus r.w.J) D₀)
    (fine : Γ ⊢[PRAAx] le (RHContourRealMeshPayment.floor modulus r.w.J D₀ Gn) h)
    (meshStage : Γ ⊢[PRAAx] le (stage modulus r.w.J D₀ Gn) t)
    (rightStage : Γ ⊢[PRAAx] le (RHContourRealAxisPayment.threshold modulus r.w.J) t)
    (room : Γ ⊢[PRAAx] le (two*TwistThetaReportClearance.scale modulus r.d r.w.J r.frame.r.C) W)
    (twist : Γ ⊢[PRAAx] le (two*TwistThetaReportClearance.scale modulus r.d r.w.J r.frame.r.C) F)
    (origin : Γ ⊢[PRAAx] le (two*r.w.E) F)
    (wide : Γ ⊢[PRAAx] le (sepDen modulus r.w.J D₀ Gn (num 3)) F)
    (hK : r.K = tailCoefficient) (hκ : Γ ⊢[PRAAx] axis r.κ)
    (hpad : Γ ⊢[PRAAx] le (padding modulus r.d r.w.J) t)
    (hAnchor : Γ ⊢[PRAAx] le (RHContourAnchorClearance.separation modulus r.d r.w.J) F)
    (budget : Γ ⊢[PRAAx] le (costAt modulus A r.priorRadius r.w.E r.frame.r.cap) Gn)
    (fixed : Γ ⊢[PRAAx] r.correctedGuards W (h*succ Gn) c P t m I A B F M A0 AR) :
    let H := h*succ Gn
    let S := denominator W r.w.E H
    let G := r.correctedProgram W H c P t m I
    let g := r.realGrid W H c P
    let grid := r.longGrid (r.initialLength W H c P)
    let B₀ := RHContourRealMeshPayment.B modulus r.w.J D₀ Gn
    let Ek₀ := Ek modulus r.w.J D₀ Gn
    Γ ⊢[PRAAx] rules g (r.majorant grid) c G (r.realDeterminant W H t m)
      (numProgram modulus r.w.J one D₀ Gn B₀ Ek₀ S) (denProgram D₀ Ek₀ S) (r.duration W H) P (var 0) ⋏
      r.marginStart W t m D₀ Gn H B₀ Ek₀ := by
  intro H S G g grid B₀ Ek₀
  let k := r.realStage t m
  let kp := r.realPrincipal t m
  let T := r.duration W H
  let ctr := centres r.w.J W r.w.E H
  let rb := pole r.w.J r.w.C r.w.E
  let r₀ := chartOrigin r.w.J
  let Ru := r.realRegular t m
  let Rt := r.realTwisted t m
  let μ := direction W r.w.E H
  let Q := r.correctionTable W H c P I
  let d := r.initialDegree W H c P
  let a := r.majorant grid
  let ar := RHContourRealAxisPayment.precision modulus r.w.J
  let τ := W*r.w.E*h
  have paid := r.margin_budget W t m h D₀ Gn hN hW base fine meshStage rightStage
  ipra_rcases paid as ⟨hH,hS,mesh,right,first⟩
  have geom := r.reportGeometry hN
  ipra_rcases geom as ⟨hE,hC,half,_⟩
  have path := r.polar_path W H t m F one D₀ Gn B₀ Ek₀ τ (num 3)
    hN late hW hH room twist origin wide mesh
  have coeff := r.coefficient_bounds t m hN hK hpad
  have hKReal : Γ ⊢[PRAAx] axis r.K := by
    rw [hK]
    exact (GaussianPositiveExponentialTermBound.actual_positive_fraction _ _ (le_refl _)).andE₁
  have nonneg : Γ ⊢[PRAAx] positiveTerms a (largest g c T P (var 0)) (var 0) := by
    simp only [a,majorant,RHContourRealIndex.positive]
    exact signs grid _ x r.p r.w.C r.w.E r.K r.κ r.w.f hKReal hκ
      (natural_factor (GeneratedExponentTables.count modulus))
  have k₀ : Γ ⊢[PRAAx] le (padding modulus r.d r.w.J) k := le_trans hpad (le_add_right _ _)
  have anchors := RHContourAnchorClearance.at_one modulus r.d r.w.J k F (r.selected hN) k₀ hAnchor
  have left := RHContourRealAxisObservation.slope (Γ := Γ) r.K rb r.w.f r₀ Ru Rt μ Q d
    modulus r.w.J k kp one D₀ Gn B₀ Ek₀ S W r.w.E H g c a
    r.w.C P (var 0) A B F M (scale W r.w.E H) A0 AR r.frame.r.cap r.priorRadius
  simp only [readDatum] at left
  have actual := left fixed nonneg path.andE₁ anchors.andE₁ anchors.andE₂
    (r.twisted_cap W H t m hN late hW hH) hW hE hH (le_of_lt hC) half
    (.eqRefl rb) (.eqRefl r₀) (.eqRefl r.w.f) (.eqRefl Ru) coeff.andE₁ coeff.andE₂ budget (.eqRefl S)
  have next := RHContourRealAxisRules.of_unit_slope (Γ := Γ) g c a G modulus r.w.J k kp one
    D₀ Gn B₀ Ek₀ S W r.w.E H r.w.C (unit k) ar τ (num 3) P (var 0)
  simp only [readDatum] at next
  have advance := next mesh right hW hE hH (le_of_lt hC) half (.eqRefl _) hS actual
  exact .andI (RHContourRealCorrectedRules.assemble g c a r.K rb r.w.f r₀ Ru Rt μ Q d ctr
    (r.realDeterminant W H t m) (numProgram modulus r.w.J one D₀ Gn B₀ Ek₀ S)
    (denProgram D₀ Ek₀ S) T P (var 0) A B F M (scale W r.w.E H) A0 AR
    fixed advance path.andE₁ path.andE₂) first

#print axioms real_rules

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
