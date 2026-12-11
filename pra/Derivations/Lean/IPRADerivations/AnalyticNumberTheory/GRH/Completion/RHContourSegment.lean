import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourWeightLower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourWindowCosts
import IPRADerivations.Core.InductTactics

/-! A line segment between two nodes on one side of the marked
rectangle. Each interpolation point belongs to a common refinement.
The step count is independent of the original refinement. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSegment

open_ipra
open LeanProofs.IPRA.Analysis
open ContourJoinNodeClear (onContour subst_onContour)
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_bounded)
open GaussianRationalHorner (qadd qmul)
open GaussianRationalMetric (bounded qsub)
open RetainedHorizontalContourGeometry (centered)
open RHContourWindowCosts (base_bound room radius)
open WeightedContourSides (contour_node_bounded)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Both endpoints lie on the same supporting line. -/
def side (A S X U x j y l : PTm n) : Fm PTm n :=
  (((x ≐ A*X) ⋏ (y ≐ A*X)) ⋎ ((x ≐ two*(A*S)) ⋏ (y ≐ two*(A*S)))) ⋎
    (((j ≐ zero) ⋏ (l ≐ zero)) ⋎ ((j ≐ two*(A*U)) ⋏ (l ≐ two*(A*U))))

ipra_subst side [two]

def mix (T i a b : PTm n) := monus T i*a+i*b
ipra_subst mix

theorem constant (T i a b A X : PTm n)
    (hi : Γ ⊢[PRAAx] le i T) (ha : Γ ⊢[PRAAx] a ≐ A*X) (hb : Γ ⊢[PRAAx] b ≐ A*X) :
    Γ ⊢[PRAAx] mix T i a b ≐ T*A*X :=
  (congrAdd (congrMul (.eqRefl _) ha) (congrMul (.eqRefl _) hb)).eqTrans
    ((by ipra_ring : Γ ⊢[PRAAx] monus T i*(A*X)+i*(A*X) ≐ (i+monus T i)*A*X).eqTrans
      (congrMul (congrMul (eq_add_of_le hi).eqSymm (.eqRefl _)) (.eqRefl _)))

theorem stays (A S X U x j y l T i : PTm n)
    (hi : Γ ⊢[PRAAx] le i T) (a : Γ ⊢[PRAAx] onContour A S X U x j)
    (b : Γ ⊢[PRAAx] onContour A S X U y l) (same : Γ ⊢[PRAAx] side A S X U x j y l) :
    Γ ⊢[PRAAx] onContour (T*A) S X U (mix T i x y) (mix T i j l) := by
  have sum := eq_add_of_le hi
  have lo := congrMul sum (.eqRefl (A*X))
  have high := congrMul sum (.eqRefl (A*S))
  have top := congrMul sum (.eqRefl (A*U))
  refine .andI (.andI ?_ (.andI ?_ ?_)) ?_
  · ipra_le! with [lo,mul_le_mul_left (monus T i) a.andE₁.andE₁,
      mul_le_mul_left i b.andE₁.andE₁] using [mix]
  · ipra_le! with [high,mul_le_mul_left (monus T i) a.andE₁.andE₂.andE₁,
      mul_le_mul_left i b.andE₁.andE₂.andE₁] using [mix]
  · ipra_le! with [top,mul_le_mul_left (monus T i) a.andE₁.andE₂.andE₂,
      mul_le_mul_left i b.andE₁.andE₂.andE₂] using [mix]
  · ipra_cases same as [v,h] with [hi]
    · apply Prf.orI₁
      ipra_cases v as [left,right] with [hi]
      · exact .orI₁ (constant _ _ _ _ _ _ hi left.andE₁ left.andE₂)
      · exact .orI₂ ((constant _ _ _ _ two (A*S) hi right.andE₁ right.andE₂).eqTrans (by ipra_ring))
    · apply Prf.orI₂
      ipra_cases h as [bottom,up] with [hi]
      · exact .orI₁ ((congrAdd (congrMul (.eqRefl _) bottom.andE₁)
          (congrMul (.eqRefl _) bottom.andE₂)).eqTrans (by ipra_ring))
      · exact .orI₂ ((constant _ _ _ _ two (A*U) hi up.andE₁ up.andE₂).eqTrans (by ipra_ring))

def atStep (a b T i : PTm n) := qadd a (qmul (radiusPoint i T) (qsub b a))
def vector (a b T F : PTm n) := qmul (radiusPoint (two*F) T) (qsub b a)
def scale (F : PTm n) := radiusPoint one (two*F)
def steps (J H F : PTm n) := num 32*F*radius J H

ipra_subst atStep
ipra_subst vector
ipra_subst scale
ipra_subst steps [radius]

theorem step (a b T F i : PTm n) (hT : Γ ⊢[PRAAx] le one T) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] qadd (atStep a b T i) (qmul (scale F) (vector a b T F)) ≐ atStep a b T (succ i) := by
  ipra_gauss_eq with [hT,Common.one_le_mul _ _ Common.one_le_two hF]
    using [atStep,vector,scale,radiusPoint,radiusNumerator]

theorem on_mesh (J A S U x j y l T i : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hS : Γ ⊢[PRAAx] le one S)
    (hT : Γ ⊢[PRAAx] le one T) (hi : Γ ⊢[PRAAx] le i T) :
    Γ ⊢[PRAAx] atStep (centered J x (A*S) j (A*U)) (centered J y (A*S) l (A*U)) T i ≐
      centered J (mix T i x y) (T*A*S) (mix T i j l) (T*A*U) := by
  have hAS := Common.one_le_mul _ _ hA hS
  have hTA := Common.one_le_mul _ _ hT hA
  have hTAS := Common.one_le_mul _ _ hTA hS
  ipra_gauss_eq with [hAS,hT,hTAS,eq_add_of_le hi] using [atStep,centered,mix,radiusPoint,radiusNumerator]

theorem steps_positive (J H F : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] le one (steps J H F) := by
  ipra_pos with [hF,RHContourWindowCosts.radius_positive (Γ := Γ) J H] using [steps]

theorem node_bound (J A S X U H x j : PTm n)
    (hA : Γ ⊢[PRAAx] le one A) (hS : Γ ⊢[PRAAx] le one S)
    (hX : Γ ⊢[PRAAx] le X (two*S)) (hU : Γ ⊢[PRAAx] le U (S*H))
    (on : Γ ⊢[PRAAx] onContour A S X U x j) :
    Γ ⊢[PRAAx] bounded (centered J x (A*S) j (A*U)) (two*radius J H) one :=
  contour_node_bounded _ _ _ _ _ _ _ _ _ hS hA hX (base_bound _ _ _ _ (Common.one_le_mul _ _ hA hS))
    (room J H A S X U hX hU) on

theorem vector_bound (J H F a b : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (ha : Γ ⊢[PRAAx] bounded a (two*radius J H) one)
    (hb : Γ ⊢[PRAAx] bounded b (two*radius J H) one) :
    Γ ⊢[PRAAx] bounded (vector a b (steps J H F) F) one (num 4) := by
  unfold vector
  have h := radius_bounded (two*F) _ (steps_positive J H F hF)
  ipra_bound_arith with [ha,hb,h] using [steps]

#print axioms stays
#print axioms step
#print axioms on_mesh
#print axioms node_bound
#print axioms vector_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourSegment
