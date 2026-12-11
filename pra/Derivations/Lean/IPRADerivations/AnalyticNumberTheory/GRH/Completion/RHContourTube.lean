import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourUniformApart
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TubeMarksOffSides

/-! A root can be far from the entire rectangle even if it lies
on a supporting line. In that case keep its distance by a single
coordinate inequality. Only nearby roots will need tube marks. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTube

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open ContourCountRoots (offSides)
open ContourJoinNodeClear (onContour)
open GaussianRationalL1 (rawDen raw_den_positive)
open GaussianRationalLowerBounds (lower)
open GaussianRationalMetric (qsub)
open RetainedHorizontalContourGeometry (centered)
open RetainedInteriorRootSquare (realPositive realNegative imagPositive imagNegative strictInterior)
open RetainedRectangleRootSelection (crossingBit crossing_bit_cases crossing_bit_iff)
open TubeMarksNodes (tubeAway node_distance real_distance height_distance factorsApart)
open TubeMarksOffSides (entry_off_sides_of_tube right_ne_of_tube)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- At distance at least 1/S outside the closed rectangle. -/
def outside (J S X U r : PTm n) : Fm PTm n :=
  let D := rawDen r
  (le (S*realPositive J r+D) (X*D+S*realNegative r) ⋎
    le (S*(two*D+realNegative r)+D) (S*realPositive J r)) ⋎
  (le (U*D+S*imagPositive r+D) (S*imagNegative r) ⋎
    le (U*D+S*imagNegative r+D) (S*imagPositive r))

ipra_subst outside

def clear (J S X U r : PTm n) := outside J S X U r ⋎ tubeAway J S X U one r
def guarded (J S X U R : PTm n) : Fm PTm n :=
  .all (lt (var 0) (length (Syn.shift R)) ⟶
    clear (Syn.shift J) (Syn.shift S) (Syn.shift X) (Syn.shift U) (entry (Syn.shift R) (var 0)))

ipra_subst clear
ipra_subst guarded [Syn.shift_subst,Syn.subst_shift]

private theorem clash {a b D : PTm n} (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] le a b) (g : Γ ⊢[PRAAx] le (b+D) a) : Γ ⊢[PRAAx] Fm.bot :=
  le_lt_absurd _ h (by ipra_le! with [g,hd])

theorem miss (J S X U r : PTm n) (h : Γ ⊢[PRAAx] outside J S X U r) :
    Γ ⊢[PRAAx] crossingBit J S X U r ≐ zero := by
  have hd := raw_den_positive (Γ := Γ) r
  ipra_cases crossing_bit_cases J S X U r as [e,g] with [h,hd]
  · exact e
  have hit := (crossing_bit_iff _ _ _ _ _).andE₁.impE g
  refine Prf.botE _ ?_
  refine Prf.orE h (Prf.orE Prf.hyp0 ?_ ?_) (Prf.orE Prf.hyp0 ?_ ?_)
  · exact clash hd.wk2 hit.andE₁.wk2 Prf.hyp0
  · exact clash hd.wk2 (mul_le_mul_left S hit.andE₂.andE₁.wk2) Prf.hyp0
  · exact clash hd.wk2 hit.andE₂.andE₂.andE₁.wk2 Prf.hyp0
  · exact clash hd.wk2 hit.andE₂.andE₂.andE₂.wk2 Prf.hyp0

theorem off (J S X U r : PTm n) (h : Γ ⊢[PRAAx] clear J S X U r) :
    Γ ⊢[PRAAx] (crossingBit J S X U r ≐ zero) ⋎ strictInterior J S X U r := by
  ipra_cases h as [out,tube]
  · exact .orI₁ (miss _ _ _ _ _ out)
  exact entry_off_sides_of_tube _ _ _ _ _ _ (le_refl _) tube.andE₁ tube.andE₂.andE₂
    (.impI (right_ne_of_tube _ _ _ _ (le_refl _) tube.andE₂.andE₁.wk))

theorem off_sides (J S X U R : PTm n) (h : Γ ⊢[PRAAx] guarded J S X U R) :
    Γ ⊢[PRAAx] offSides J S X U R :=
  .allI (.impI (off _ _ _ _ _ (h.allOpen.wk.impE Prf.hyp0)))

theorem exterior_distance (J S X U r A x j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (out : Γ ⊢[PRAAx] outside J S X U r) (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] lower (qsub (centered J x (A*S) j (A*U)) r) one S := by
  have hAS := Common.one_le_mul _ _ hA hS
  have pay : Γ ⊢[PRAAx] le (one*((A*S)*rawDen r)) (S*(A*rawDen r)) := by ipra_le!
  have lo := mul_le_mul_left (rawDen r) on.andE₁.andE₁
  have hi := mul_le_mul_left (rawDen r) on.andE₁.andE₂.andE₁
  have top := mul_le_mul_left (rawDen r) on.andE₁.andE₂.andE₂
  ipra_cases out as [v,h] with [hAS,hS,pay,lo,hi,top]
  · refine real_distance _ _ _ _ _ _ _ _ _ hAS hS ?_ pay
    ipra_cases v as [l,b] with [lo,hi]
    · exact .orI₂ (by ipra_le! with [lo,mul_le_mul_left A l])
    · exact .orI₁ (by ipra_le! with [hi,mul_le_mul_left A b])
  · refine height_distance _ _ _ _ _ _ _ _ _ hAS hS ?_ pay
    ipra_cases h as [b,t] with [top]
    · exact .orI₂ (by ipra_le! with [mul_le_mul_left A b])
    · exact .orI₁ (by ipra_le! with [top,mul_le_mul_left A t])

theorem distance (J S X U r A x j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (h : Γ ⊢[PRAAx] clear J S X U r) (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] lower (qsub (centered J x (A*S) j (A*U)) r) one S :=
  .orE h (exterior_distance _ _ _ _ _ _ _ _ hS.wk hA.wk Prf.hyp0 on.wk)
    (node_distance _ _ _ _ _ _ _ _ _ hS.wk hA.wk Prf.hyp0 on.wk)

theorem separation (J S X U R A x j : PTm n)
    (hS : Γ ⊢[PRAAx] le one S) (hA : Γ ⊢[PRAAx] le one A)
    (h : Γ ⊢[PRAAx] guarded J S X U R) (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] factorsApart R (centered J x (A*S) j (A*U)) one S := by
  ipra_enter [hi] with [hS,hA,on]
  exact distance _ _ _ _ _ _ _ _ hS hA (h.allOpen.wk.impE hi) on

#print axioms off_sides
#print axioms exterior_distance
#print axioms separation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourTube
