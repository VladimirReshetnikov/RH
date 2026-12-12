import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionInitialChoice

/-! Evaluate the real anchor before inserting it as the second
coefficient of the request. Only the two original integer parameters
determine the prime and the path coordinates. With the precision and
norm bounds fixed, changing the coefficients preserves the anchor. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 3700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRationalMetric (distanceBounded)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionTowerContour (Chart)
open RHContourInitialApproximation (opening)
open RHContourMellinModel (normalizer)
open RHContourRealCentre (point)
open RHContourRealModelReference (anchor)
open RHContourRealPath (scale)
open TubeMarksNodes (factorsApart)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)

variable {Γ : List (Fm PTm 1)} (r : Request) (W D c P t F U H T : PTm 1)

private theorem fields :
    r.w.J = r.frame.J ∧ r.w.C = RHContourTubeMarks.C r.frame.T ∧
    r.w.E = RHContourTubeMarks.E r.frame.T := ⟨rfl,rfl,rfl⟩

theorem sameFrame (s : Request) (hN : s.N = r.N) (hy : s.y = r.y) :
    s.w.J = r.w.J ∧ s.w.C = r.w.C ∧ s.w.E = r.w.E ∧ s.d = r.d := by
  have eq : s.frame = r.frame := by unfold frame; rw [hN,hy]
  exact ⟨s.fields.1.trans ((congrArg Chart.J eq).trans r.fields.1.symm),
    s.fields.2.1.trans ((congrArg (fun u : Chart 1 => RHContourTubeMarks.C u.T) eq).trans r.fields.2.1.symm),
    s.fields.2.2.trans ((congrArg (fun u : Chart 1 => RHContourTubeMarks.E u.T) eq).trans r.fields.2.2.symm),
    congrArg Chart.d eq⟩

theorem sameSchedule (s : Request) (hN : s.N = r.N) (hy : s.y = r.y) :
    s.initialLevel W D c P = r.initialLevel W D c P ∧
    s.precisionFloor t F U H T = r.precisionFloor t F U H T ∧
    s.precision W D c P F U H T = r.precision W D c P F U H T := by
  obtain ⟨j,C,E,q⟩ := r.sameFrame s hN hy
  have h := r.sameLevels W D c P s C E
  exact ⟨h.1,by simp only [precisionFloor,realFloor,j,q],
    by simp only [precision,h.2,j,q]⟩

def initialAnchor :=
  let m := r.precision W D c P F U H T
  anchor (normalizer modulus) (chartOrigin r.w.J) (r.realRegular t m) (r.realTwisted t m)

theorem sameAnchor (s : Request) (hN : s.N = r.N) (hy : s.y = r.y) :
    s.initialAnchor W D c P t F U H T = r.initialAnchor W D c P t F U H T := by
  obtain ⟨j,_,_,q⟩ := r.sameFrame s hN hy
  have m := (r.sameSchedule W D c P t F U H T s hN hy).2.2
  simp only [initialAnchor,realRegular,realTwisted,realStage,j,q,m]

theorem initialOpening
    (hκ : Γ ⊢[PRAAx] distanceBounded r.κ
      (r.initialAnchor W D c P t F U H T) T
      (unit (r.precision W D c P F U H T)))
    (hF : Γ ⊢[PRAAx] le one F)
    (wide : Γ ⊢[PRAAx] le (one*num 128*(two*F)) (scale W r.w.E D)) :
    let m := r.precision W D c P F U H T
    let u := r.realStage t m
    let z := point r.w.J W r.w.E D zero
    let a := chartOne (chartOrigin r.w.J)
    let R := r.realRegular t m
    let S := r.realTwisted t m
    (Γ ⊢[PRAAx] factorsApart R z one F) → (Γ ⊢[PRAAx] factorsApart S z one F) →
    (Γ ⊢[PRAAx] factorsApart R a one F) → (Γ ⊢[PRAAx] factorsApart S a one F) →
    (Γ ⊢[PRAAx] opening modulus r.d r.w.J u (unit u) m W
      r.w.E D r.κ F T) := by
  intro m u z a R S hr hs hr' hs'
  exact .andI hF (.andI wide (.andI hr (.andI hs (.andI hr' (.andI hs' hκ)))))

#print axioms sameFrame
#print axioms sameSchedule
#print axioms sameAnchor
#print axioms initialOpening

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionQueryRule.Request
