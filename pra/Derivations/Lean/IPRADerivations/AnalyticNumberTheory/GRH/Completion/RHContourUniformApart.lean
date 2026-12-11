import IPRADerivations.Core.InductTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.AgreementChainModel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourModelBound

/-! A common separation for the continuation argument at every point
of the marked contour. The cleared integral inequalities of the original
rectangle leave a gap of at least A on refinement by A. Cancelling this
factor removes the refinement from the denominator of the bound. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourUniformApart

open_ipra
open LeanProofs.IPRA.Analysis
open AgreementChainModel (centreApart)
open ContourCountRoots (offSides capped)
open ContourJoinNodeClear (onContour subst_onContour exterior_cases)
open ContourJoinTwoLists (refinement_ge)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (qsub)
open RetainedHorizontalContourGeometry (centered subst_centered)
open RetainedInteriorRootSquare (strictInterior realPositive realNegative imagPositive imagNegative)
open RetainedRectangleRootSelection (crossingBit)
open RHContourModelBound (commonCap all_caps)
open TubeMarksNodes (real_distance height_distance factorsApart)
open TubeMarksSearch (apart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- A gap of A in one of the two cleared coordinates. -/
def gap (J A S U x j r : PTm n) : Fm PTm n :=
  apart (rawDen r*x+(A*S)*realNegative r) ((A*S)*realPositive J r) A ⋎
  apart (rawDen r*j+(A*S)*imagNegative r) (rawDen r*(A*U)+(A*S)*imagPositive r) A

theorem exterior (J S X U A x j r : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (miss : Γ ⊢[PRAAx] crossingBit J S X U r ≐ zero)
    (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] gap J A S U x j r := by
  have lo := mul_le_mul_left (rawDen r) on.andE₁.andE₁
  have hi := mul_le_mul_left (rawDen r) on.andE₁.andE₂.andE₁
  have top := mul_le_mul_left (rawDen r) on.andE₁.andE₂.andE₂
  have hAS := refinement_ge A S hS
  ipra_cases exterior_cases J S X U r miss as [v,h] with [lo,hi,top,hAS]
  · apply Prf.orI₁
    ipra_cases v as [l,b] with [lo,hi,hAS]
    · exact .orI₂ (by ipra_le! with [lo,mul_le_mul_left A l])
    · exact .orI₁ (by ipra_le! with [hi,hAS,mul_le_mul_left (A*S) b])
  · apply Prf.orI₂
    ipra_cases h as [b,t] with [top]
    · exact .orI₂ (by ipra_le! with [mul_le_mul_left A b])
    · exact .orI₁ (by ipra_le! with [top,mul_le_mul_left A t])

theorem interior (J S X U A x j r : PTm n) (hS : Γ ⊢[PRAAx] le one S)
    (hit : Γ ⊢[PRAAx] strictInterior J S X U r)
    (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] gap J A S U x j r := by
  unfold strictInterior at hit
  ipra_rcases hit as ⟨left,right,bottom,top⟩
  have hAS := refinement_ge A S hS
  ipra_cases on.andE₂ as [v,h] with [left,right,bottom,top,hAS]
  · apply Prf.orI₁
    ipra_cases v as [l,b] with [left,right,hAS]
    · exact .orI₁ (by ipra_le! with [mul_le_mul_left A left,congrMul (.eqRefl (rawDen r)) l])
    · exact .orI₂ (by
        ipra_le! with [hAS,mul_le_mul_left (A*S) right,congrMul (.eqRefl (rawDen r)) b])
  · apply Prf.orI₂
    ipra_cases h as [b,t] with [bottom,top]
    · exact .orI₁ (by ipra_le! with [mul_le_mul_left A bottom,congrMul (.eqRefl (rawDen r)) b])
    · exact .orI₂ (by ipra_le! with [mul_le_mul_left A top,congrMul (.eqRefl (rawDen r)) t])

/-- The scale F only has to dominate the original S times the raw
denominator of the root. -/
theorem node (J S X U A x j r F : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (cap : Γ ⊢[PRAAx] le (S*rawDen r) F)
    (avoid : Γ ⊢[PRAAx] (crossingBit J S X U r ≐ zero) ⋎ strictInterior J S X U r)
    (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] lower (qsub (centered J x (A*S) j (A*U)) r) one F := by
  have hAS := Common.one_le_mul _ _ hA hS
  have hF := le_trans (Common.one_le_mul _ _ hS (raw_den_positive _)) cap
  have paid : Γ ⊢[PRAAx] le (one*((A*S)*rawDen r)) (F*A) := by
    ipra_le! with [mul_le_mul_left A cap]
  have g : Γ ⊢[PRAAx] gap J A S U x j r :=
    .orE avoid (exterior _ _ _ _ _ _ _ _ hS.wk Prf.hyp0 on.wk)
      (interior _ _ _ _ _ _ _ _ hS.wk Prf.hyp0 on.wk)
  exact .orE g (real_distance _ _ _ _ _ _ _ _ _ hAS.wk hF.wk Prf.hyp0 paid.wk)
    (height_distance _ _ _ _ _ _ _ _ _ hAS.wk hF.wk Prf.hyp0 paid.wk)

theorem list (J S X U A x j R F : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (cap : Γ ⊢[PRAAx] le (commonCap J S U R) F)
    (off : Γ ⊢[PRAAx] offSides J S X U R) (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] factorsApart R (centered J x (A*S) j (A*U)) one F := by
  have caps := all_caps (Γ := Γ) J S U R
  ipra_enter [hi] with [hS,hA,cap,on] using [RHContourModelBound.subst_commonCap]
  have paid := (caps.allOpen.wk.impE hi).andE₂
  simp only [Syn.shift,RHContourModelBound.subst_commonCap] at paid
  exact node _ _ _ _ _ _ _ _ _ hS hA (le_trans paid cap)
    (off.allOpen.wk.impE hi) on

def scale (J S U Ru Rt rb : PTm n) :=
  commonCap J S U Ru+commonCap J S U Rt+S*rawDen rb

theorem positive (J S U Ru Rt rb : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le one (scale J S U Ru Rt rb) :=
  le_trans (Common.one_le_mul _ _ hS (raw_den_positive rb)) (le_add_left _ _)

/-- The same model separation works on all four sides and every
refinement. No tube hypothesis on the full supporting lines is needed. -/
theorem centre (J S X U A x j Ru Rt rb : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (offU : Γ ⊢[PRAAx] offSides J S X U Ru) (offT : Γ ⊢[PRAAx] offSides J S X U Rt)
    (miss : Γ ⊢[PRAAx] crossingBit J S X U rb ≐ zero)
    (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] centreApart rb Ru Rt (centered J x (A*S) j (A*U)) one (scale J S U Ru Rt rb) :=
  .andI (list _ _ _ _ _ _ _ _ _ hS hA (le_trans (le_add_right _ _) (le_add_right _ _)) offU on)
    (.andI (list _ _ _ _ _ _ _ _ _ hS hA (le_trans (le_add_left _ _) (le_add_right _ _)) offT on)
      (node _ _ _ _ _ _ _ _ _ hS hA (le_add_left _ _) (.orI₁ miss) on))

#print axioms node
#print axioms list
#print axioms centre

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourUniformApart
