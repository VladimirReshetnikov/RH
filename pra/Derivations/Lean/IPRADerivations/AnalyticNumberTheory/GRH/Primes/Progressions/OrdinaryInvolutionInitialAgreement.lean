import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionInitialApproximation

/-! The initial disk of the scheduled ordinary continuation. Only
the finite prefix correction appears here, because the majorant and
the signed Mellin weight coincide on every later panel. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4800

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open FinitePolePilotDisk (innerAgreement)
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded qnegative)
open GaussianRationalReciprocal (reciprocal)
open OrdinaryInvolutionLogEulerRows (modulus)
open PoleSumChart (polarApart polarCap)
open RHContourChartPoles (pole)
open RHContourInitialAgreement (agreement window)
open RHContourInitialApproximation (opening)
open RHContourInitialBudget (cost)
open RHContourInitialCosts (degree)
open RHContourInitialDiskFit (chart)
open RHContourInitialSplit (agree corrected table)
open RHContourMellinWindow (weightBody)
open RHContourRealBound (windows)
open RHContourRealCentre (point direction direction_bound)
open RHContourRealIndex (indexed)
open RHContourRealModelReference (anchor)
open RHContourRealPath (scale scale_positive)
open TubeMarksNodes (factorsApart)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)
open ZeroFreeModelChart (zeroFreeBounds)
open ZeroFreeModelWeights (reducedList)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D c P t F m : PTm 1)

theorem initialAgreement (U H T M A0 AR A I Q : PTm 1)
    (tests : Γ ⊢[PRAAx] r.initialTests W D c P t F m U H)
    (paid : Γ ⊢[PRAAx] le (cost modulus r.d r.w.J U H T F*unit (r.initialDigits W D c P+two)) (unit m))
    (hF : Γ ⊢[PRAAx] le one F)
    (wide : Γ ⊢[PRAAx] le (one*num 128*(two*F)) (scale W r.w.E D))
    (hA0 : Γ ⊢[PRAAx] le (num 3*F) A0)
    (hA : Γ ⊢[PRAAx] le ((M*(num 3*F)+M*(num 3*F))+two*(A0*AR)) A) :
    let g := r.realGrid W D c P
    let h := r.longGrid (r.initialLength W D c P)
    let N := RHContourInitialPrime.count g (r.initialLevel W D c P) (var 0)
    let τ := indexed (weightBody h) r.payload
    let α := r.majorant h
    let p := r.initialDigits W D c P
    let d := r.initialDegree W D c P
    let R := r.realRegular t m
    let S := r.realTwisted t m
    let r0 := chartOrigin r.w.J
    let rb := pole r.w.J r.w.C r.w.E
    let f := r.w.f
    let a := point r.w.J W r.w.E D zero
    let μ := direction W r.w.E D
    (Γ ⊢[PRAAx] polarApart rb r0 R S a one F) →
    (Γ ⊢[PRAAx] factorsApart R (chartOne r0) one F) →
    (Γ ⊢[PRAAx] factorsApart S (chartOne r0) one F) →
    (Γ ⊢[PRAAx] distanceBounded r.κ (anchor f r0 R S) T (unit m)) →
    (Γ ⊢[PRAAx] zeroFreeBounds r.K (anchor f r0 R S) R
      (reducedList (qnegative (reciprocal f)) r0 R) S (reducedList (reciprocal f) r0 S) M) →
    (Γ ⊢[PRAAx] le (polarCap R S F M) AR) →
    (Γ ⊢[PRAAx] le (RHContourRealInitialClock.floor R S F M A0 AR A) p) →
    (Γ ⊢[PRAAx] le I N) →
    (Γ ⊢[PRAAx] agree α τ I N (var 0)) →
    (Γ ⊢[PRAAx] corrected g α τ I d (var 0) Q (chart r.K rb f r0 R S a μ d)) →
    (Γ ⊢[PRAAx] innerAgreement (table g α d (inst3 (windows g c) zero p (var 0)) (var 0)) Q p) := by
  intro g h N τ α p d R S r0 rb f a μ far hu hw sample bounds hAR hp hI tail added
  have start : Γ ⊢[PRAAx] opening modulus r.d r.w.J (r.realStage t m) (unit (r.realStage t m))
      m W r.w.E D r.κ F T :=
    .andI hF (.andI wide (.andI far.andE₂.andE₁ (.andI far.andE₁
      (.andI hu (.andI hw sample)))))
  have near := r.initialApproximation W D c P t F m U H T tests start paid
  have path := tests.andE₂.andE₂.andE₁.andE₁
  have hW := path.andE₁
  have hE := path.andE₂.andE₁
  have hD := path.andE₂.andE₂.andE₁
  have eq : Γ ⊢[PRAAx] inst3 (windows g c) zero p (var 0) ≐ N := window g c (r.duration W D) P (var 0)
  ipra_rw [eq]
  exact agreement g α τ r.K rb f r0 R S a μ F M (scale W r.w.E D) A0 AR A p N I (var 0)
    (degree (r.initialLevel W D c P) (succ m) r.K r.κ d) Q hF (scale_positive _ _ _ hW hE hD)
    far bounds (direction_bound _ _ _ hW hE hD) wide hA0 hAR hA hp hI tail near
    (le_add_right _ _) added

#print axioms initialAgreement

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
