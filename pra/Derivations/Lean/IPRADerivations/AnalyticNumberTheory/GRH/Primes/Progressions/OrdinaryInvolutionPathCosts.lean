import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionPrepared
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionMarginBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourRealAxisSlope

/-! Choose the real path before forming the Taylor lists. The
determinant slope uses a bound on the two coefficients at the
anchor. Only after fixing that slope do we choose the separation
and the model budget for the intermediate germs. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 4400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Path

open_ipra
open LeanProofs.IPRA.Analysis
open KappaLinkBound (kappaCap)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionQueryRule (Request)
open RHContourAnchorClearance (separation)
open RHContourAnchorPayment (padding)
open RHContourRealAxisPayment (threshold)
open RHContourRealAxisSlope (costAt)
open RHContourRealMeshPayment (stage)
open RHContourRealPath (scale)
open VerticalSchemaApart (sepDen)

variable {Γ : List (Fm PTm 1)} (r : Request)

def right := RHContourRealRightProduct.denominator modulus r.w.J
def radius := one+num 4+kappaCap modulus r.d r.w.J
def report := two*TwistThetaReportClearance.scale modulus r.d r.w.J r.frame.r.C
def width := two+report r

variable (C : PTm 1)

def slope := costAt modulus C (radius r) r.w.E r.frame.r.cap

def gap :=
  separation modulus r.d r.w.J + report r + two*r.w.E +
    sepDen modulus r.w.J (right r) (slope r C) (num 3)

def refinement :=
  RHContourRealMeshPayment.floor modulus r.w.J (right r) (slope r C) +
    num 128 + one*num 128*(two*gap r C)

def depth :=
  r.frame.r.split + stage modulus r.w.J (right r) (slope r C) + threshold modulus r.w.J

def guards (W h t F D₀ Gn : PTm 1) :=
  le two W ⋏ le r.frame.r.split t ⋏ le (right r) D₀ ⋏
  le (RHContourRealMeshPayment.floor modulus r.w.J D₀ Gn) h ⋏
  le (stage modulus r.w.J D₀ Gn) t ⋏ le (threshold modulus r.w.J) t ⋏
  le (report r) W ⋏ le (report r) F ⋏ le (two*r.w.E) F ⋏
  le (sepDen modulus r.w.J D₀ Gn (num 3)) F ⋏
  le (padding modulus r.d r.w.J) t ⋏ le (separation modulus r.d r.w.J) F ⋏
  le (slope r C) Gn

theorem transport (s : Request) (hN : s.N = r.N) (hy : s.y = r.y) (W h t F D₀ Gn : PTm 1) :
    guards s C W h t F D₀ Gn = guards r C W h t F D₀ Gn := by
  obtain ⟨j,_,e,d⟩ := r.sameFrame s hN hy
  have frame : s.frame = r.frame := by unfold Request.frame; rw [hN,hy]
  simp only [guards,right,report,slope,radius,j,e,d,frame]

theorem paid :
    let t := padding modulus r.d r.w.J + depth r C
    Γ ⊢[PRAAx] guards r C (width r) (refinement r C) t (gap r C) (right r) (slope r C) := by
  unfold guards
  ipra_split! <;> ipra_le! using [width,refinement,depth,gap]

theorem room (hN : Γ ⊢[PRAAx] le (num 100) r.N) :
    let F := gap r C
    let D := refinement r C*succ (slope r C)
    Γ ⊢[PRAAx] le one D ⋏ le (num 128) (r.w.E*D) ⋏
      le (one*num 128*(two*F)) (scale (width r) r.w.E D) := by
  intro F D
  have e : Γ ⊢[PRAAx] le one r.w.E := (r.reportGeometry hN).andE₁
  have w : Γ ⊢[PRAAx] le one (width r) := by ipra_pos using [width]
  have large : Γ ⊢[PRAAx] le (refinement r C) D :=
    le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ (Common.one_le_succ _))
  have hD : Γ ⊢[PRAAx] le (num 128) D := le_trans (by ipra_le! using [refinement]) large
  have hE : Γ ⊢[PRAAx] le D (r.w.E*D) :=
    le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right D e)
  have hW : Γ ⊢[PRAAx] le (r.w.E*D) (scale (width r) r.w.E D) :=
    le_congr (one_mul _) (by unfold scale; ipra_ring) (mul_le_mul_right _ w)
  exact .andI (le_trans (by ipra_pos) hD) (.andI (le_trans hD hE)
    (le_trans (le_trans (le_add_left _ _) large) (le_trans hE hW)))

#print axioms paid
#print axioms room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.Path
