import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourSegment

/-! Reach every boundary point by three straight segments starting
at the physical point 2. Repeating an endpoint is allowed, so the
same three precision schedules suffice for all target points. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourThreeSides

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Signum (sg sg_zero)
open ContourJoinNodeClear (onContour)
open RetainedHorizontalContourGeometry (centered)
open RHContourSegment (side)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Use the lower edge for a point on the lower edge and the
upper edge otherwise. -/
def turn (A U j : PTm n) := sg j*(two*(A*U))

theorem edge (A U j : PTm n) :
    Γ ⊢[PRAAx] (turn A U j ≐ zero) ⋎ (turn A U j ≐ two*(A*U)) := by
  unfold turn
  ipra_cases Common.sg_zero_or_one j as [a,b]
  · exact .orI₁ ((congrMul a (.eqRefl _)).eqTrans (zero_mul _))
  · exact .orI₂ ((congrMul b (.eqRefl _)).eqTrans (one_mul _))

theorem last_side (A S X U x j : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hU : Γ ⊢[PRAAx] le one U)
    (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] side A S X U x (turn A U j) x j := by
  have high := Common.one_le_mul _ _ Common.one_le_two (Common.one_le_mul _ _ hA hU)
  ipra_cases on.andE₂ as [v,h] with [high]
  · apply Prf.orI₁
    ipra_cases v as [left,right]
    · exact .orI₁ (.andI left left)
    · exact .orI₂ (.andI right right)
  · apply Prf.orI₂
    ipra_cases h as [b,t] with [high]
    · exact .orI₁ (.andI ((congrMul ((Common.congrSg b).eqTrans sg_zero) (.eqRefl _)).eqTrans
        (zero_mul _)) b)
    · have e := Common.sg_of_one_le (le_congr (.eqRefl _) t.eqSymm high)
      exact .orI₂ (.andI ((congrMul e (.eqRefl _)).eqTrans (one_mul _)) t)

/-- A common three-segment route, with both intermediate vertices
and all supporting lines explicit. -/
theorem route (A S X U x j : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hU : Γ ⊢[PRAAx] le one U)
    (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    let r := two*(A*S)
    let t := turn A U j
    Γ ⊢[PRAAx] onContour A S X U r (A*U) ⋏ onContour A S X U r t ⋏
      onContour A S X U x t ⋏ side A S X U r (A*U) r t ⋏
      side A S X U r t x t ⋏ side A S X U x t x j := by
  intro r t
  have lo := on.andE₁.andE₁
  have hi := on.andE₁.andE₂.andE₁
  have h := edge (Γ := Γ) A U j
  have ht : Γ ⊢[PRAAx] le t (two*(A*U)) :=
    .orE h (le_congr Prf.hyp0.eqSymm (.eqRefl _) (zero_le _))
      (le_congr Prf.hyp0.eqSymm (.eqRefl _) (le_refl _))
  have same : Γ ⊢[PRAAx] side A S X U r t x t :=
    .orI₂ (.orE h (.orI₁ (.andI Prf.hyp0 Prf.hyp0)) (.orI₂ (.andI Prf.hyp0 Prf.hyp0)))
  have start : Γ ⊢[PRAAx] onContour A S X U r (A*U) :=
    .andI (.andI (le_trans lo hi) (.andI (le_refl _) (by ipra_le!))) (.orI₁ (.orI₂ (.eqRefl _)))
  have first : Γ ⊢[PRAAx] onContour A S X U r t :=
    .andI (.andI (le_trans lo hi) (.andI (le_refl _) ht)) (.orI₂ h)
  have second : Γ ⊢[PRAAx] onContour A S X U x t :=
    .andI (.andI lo (.andI hi ht)) (.orI₂ h)
  exact .andI start (.andI first (.andI second (.andI (.orI₁ (.orI₂ (.andI (.eqRefl _) (.eqRefl _))))
    (.andI same (last_side _ _ _ _ _ _ hA hU on)))))

def base (J : PTm n) := centered J two one zero zero

theorem base_at (J A S U : PTm n) (hA : Γ ⊢[PRAAx] le one A) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] base J ≐ centered J (two*(A*S)) (A*S) (A*U) (A*U) := by
  ipra_gauss_eq with [Common.one_le_mul _ _ hA hS] using [base,centered]

#print axioms route
#print axioms base_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourThreeSides
