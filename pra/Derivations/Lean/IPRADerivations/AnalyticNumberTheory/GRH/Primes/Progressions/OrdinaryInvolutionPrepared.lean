import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionPriced
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealEndCorrection

/-! Choose the terminal allowance before the complex mesh and the
real path. The scale, clearance and split floor depend only on the
original frame and remain the same when the allowance is inserted. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 5200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open OrdinaryInvolutionLogEulerRows (modulus)
open PoleSumChart (polarApart polarCap)
open RHContourAnchorClearance (separation)
open RHContourAnchorPayment (padding)
open RHContourChartPoles (pole)
open RHContourCorrectionPrefix (cap)
open RHContourRealCentre (point)
open RHContourRealEndValue (allowance)
open RHContourRealPath (scale)
open TubeMarksNodes (factorsApart)
open WeightedContourRH (chartOrigin)
open WeightedContourTables (chartOne)

variable {Γ : List (Fm PTm 1)}

def terminalBudget (N y F j U V : PTm 1) :=
  let a := basis N y zero
  allowance F (a.modelWeight F) U V (cap j a.U a.V)

variable (N y W D t F j L₀ U V : PTm 1)

def prepared := priced N y (terminalBudget N y F j U V) W D t F j L₀
def preparedBound := pricedBound N y (terminalBudget N y F j U V) W D t F j L₀

theorem prepared_frame :
    let a := basis N y zero
    let s := prepared N y W D t F j L₀ U V
    let r := s.actual N y
    r.w.J = a.base.w.J ∧ r.w.C = a.base.w.C ∧ r.w.E = a.base.w.E ∧ r.d = a.base.d := by
  intro a s r
  exact a.base.sameFrame r rfl rfl

private theorem sameWeight (N y A F : PTm 1) :
    (basis N y A).modelWeight F = (basis N y zero).modelWeight F := by
  have frame := (basis N y zero).base.sameFrame (basis N y A).base rfl rfl
  unfold Data.modelWeight
  simp only [frame.1,frame.2.2.2]
  rfl

theorem prepared_stage :
    let a := basis N y zero
    let s := prepared N y W D t F j L₀ U V
    let r := s.actual N y
    let u := s.stage N y
    let m := s.precision N y
    Γ ⊢[PRAAx] le (padding modulus a.base.d a.base.w.J+t) (r.realStage u m) := by
  intro a s r u m
  have frame := a.base.sameFrame (basis N y s.A).base rfl rfl
  have eq : u = padding modulus a.base.d a.base.w.J+t := by
    change padding modulus (basis N y s.A).base.d (basis N y s.A).base.w.J+t = _
    rw [frame.1,frame.2.2.2]
  rw [← eq]
  exact le_add_right _ _

theorem prepared_opening
    (hN : Γ ⊢[PRAAx] le (num 100) N) (hw : Γ ⊢[PRAAx] le two W) (hd : Γ ⊢[PRAAx] le one D) :
    let a := basis N y zero
    let M := a.modelWeight F
    let s := prepared N y W D t F j L₀ U V
    let B := preparedBound N y W D t F j L₀ U V
    let r := s.actual N y
    let u := s.stage N y
    let P := s.level N y
    let m := s.precision N y
    let R := r.realRegular u m
    let S := r.realTwisted u m
    let r₀ := chartOrigin r.w.J
    let z := point r.w.J W r.w.E D zero
    let p := r.initialDigits W D s.c P
    let C := cap j a.U a.V
    (Γ ⊢[PRAAx] le (num 128) (a.base.w.E*D)) →
    (Γ ⊢[PRAAx] le (separation modulus a.base.d a.base.w.J) F) →
    (Γ ⊢[PRAAx] le (one*num 128*(two*F)) (scale W a.base.w.E D)) →
    (Γ ⊢[PRAAx] s.integers N y j) →
    (Γ ⊢[PRAAx] polarApart (pole r.w.J r.w.C r.w.E) r₀ R S z one F) →
    (Γ ⊢[PRAAx] r.observed W D s.c P (s.germ N y j) zero p ⋏
      r.correctedGuards W D s.c P u m (s.boundary N y j) C B F M (num 3*F) (polarCap R S F M) ⋏
      factorsApart R (chartOne r₀) one F ⋏ factorsApart S (chartOne r₀) one F ⋏
      le j (r.initialLevel W D s.c P) ⋏ le L₀ P) := by
  intro a M s B r u P m R S r₀ z p C room hf wide bounds far
  let A := terminalBudget N y F j U V
  obtain ⟨jEq,_,eEq,dEq⟩ := a.base.sameFrame (basis N y A).base rfl rfl
  rw [← eEq] at room wide
  rw [← dEq,← jEq] at hf
  have start := priced_opening N y A W D t F j L₀ hN hw hd room hf wide bounds far
  rw [sameWeight N y A F] at start
  exact start

#print axioms prepared_stage
#print axioms prepared_opening

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
