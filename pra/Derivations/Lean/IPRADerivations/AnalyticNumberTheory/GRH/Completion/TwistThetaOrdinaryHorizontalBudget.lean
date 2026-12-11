import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaOrdinaryRightMeshSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaStripNormalizationSchedule
import IPRADerivations.Core.OrderTactics

/-! The genuine scheduled height pays the elementary cost of the
initial plain Mellin rows on the horizontal sides. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryHorizontalBudget

open_ipra
open TwistChoiceCount (widthExponent)
open TwistThetaCommonChartSchedule (columns appendedColumns)
open TwistThetaNativeReciprocalSchedule (tailScale)
open TwistThetaOrdinaryRightMeshSchedule (accuracyDenominator)
open TwistThetaRightProductAssembly (productError)
open TwistThetaStripNormalizationSchedule (stripHeight dampingDenominator)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem scheduled_scale (q g h W : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hg : Γ ⊢[PRAAx] le one g)
    (width : Γ ⊢[PRAAx] le (TwistChoiceCount.width q g h) W) :
    Γ ⊢[PRAAx] le (num 4*num 65536) (pw (q*W) g) := by
  have exponent : Γ ⊢[PRAAx] le (num 18) (widthExponent q g h) := by
    ipra_le! using [widthExponent]
  have dyadic : Γ ⊢[PRAAx] le (pw two (num 18)) (TwistChoiceCount.width q g h) :=
    pw_le_pw_exp Common.one_le_two exponent
  have left : Γ ⊢[PRAAx] num 4*num 65536 ≐ pw two (num 18) := by ipra_pow_eq
  have grow : Γ ⊢[PRAAx] le W (q*W) := by ipra_le! with [hq]
  have positive : Γ ⊢[PRAAx] le one (q*W) :=
    le_trans (TwistChoiceCount.two_pow_positive _) (le_trans width grow)
  have power := le_congr (pw_one (q*W)) (.eqRefl _) (pw_le_pw_exp positive hg)
  exact le_congr left.eqSymm (.eqRefl _) (le_trans dyadic (le_trans width (le_trans grow power)))

private theorem columns_cap (t : PTm n) (ht : Γ ⊢[PRAAx] le one t)
    (large : Γ ⊢[PRAAx] le (num 4*num 65536) t) :
    Γ ⊢[PRAAx] le (columns t (accuracyDenominator t)) (two*num 16384*t*t*t) := by
  let C : PTm n := num 65536
  let A : PTm n := num 16384
  have time : Γ ⊢[PRAAx] le (C*C) (A*t) := by
    have read : Γ ⊢[PRAAx] C*C ≐ A*(num 4*C) := by unfold C A; ipra_ring
    exact le_congr read.eqSymm (.eqRefl _) (mul_le_mul_left A large)
  have scale : Γ ⊢[PRAAx] le (tailScale (accuracyDenominator t)) (C*t) := by
    ipra_le! with [ht] using [C, tailScale, accuracyDenominator, productError]
  have extra : Γ ⊢[PRAAx] le (appendedColumns (accuracyDenominator t)) (A*t*t*t) := by
    have read : Γ ⊢[PRAAx] (C*t)*(C*t) ≐ (C*C)*(t*t) := by ipra_ring
    have target : Γ ⊢[PRAAx] (A*t)*(t*t) ≐ A*t*t*t := by ipra_ring
    exact le_trans (le_congr (.eqRefl _) read (sq_le_sq scale))
      (le_congr (.eqRefl _) target (mul_le_mul_right (t*t) time))
  change Γ ⊢[PRAAx] le (A*t*t*t+appendedColumns (accuracyDenominator t)) (two*A*t*t*t)
  exact le_congr (.eqRefl _) (by ipra_ring) (add_le_add_left (A*t*t*t) extra)

set_option maxHeartbeats 650000 in
theorem initial_rows_budget (q g h W : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hg : Γ ⊢[PRAAx] le one g)
    (width : Γ ⊢[PRAAx] le (TwistChoiceCount.width q g h) W) :
    let t := pw (q*W) g
    let N := columns t (accuracyDenominator t)
    let Y := stripHeight (q*W) g h
    Γ ⊢[PRAAx] le (num 5*(N*N)) ((num 6*t*t*Y)*t) := by
  intro t N Y
  let A : PTm n := num 16384
  let C : PTm n := num 65536
  let U := (t*t)*t
  let H := succ h*succ h
  have large := scheduled_scale q g h W hq hg width
  have ht : Γ ⊢[PRAAx] le one t := le_trans (by ipra_le!) large
  have cap : Γ ⊢[PRAAx] le N ((two*A)*U) :=
    le_congr (.eqRefl _) (by unfold U A; ipra_ring) (columns_cap t ht large)
  have ref : Γ ⊢[PRAAx] le (num 5*((two*A)*(two*A))) ((num 6*C)*(t*t)) := by
    have numeric : Γ ⊢[PRAAx] le (num 5*((two*A)*(two*A))) ((num 6*C)*((num 4*C)*(num 4*C))) := by
      ipra_le! using [A, C]
    exact le_trans numeric (mul_le_mul_left _ (sq_le_sq large))
  have budget : Γ ⊢[PRAAx] le (num 5*(N*N)) (((num 6*C)*(t*t))*(U*U)) := by
    have paid : Γ ⊢[PRAAx] num 5*(((two*A)*U)*((two*A)*U)) ≐ (num 5*((two*A)*(two*A)))*(U*U) :=
      by ipra_ring
    exact le_trans (le_congr (.eqRefl _) paid (mul_le_mul_left (num 5) (sq_le_sq cap)))
      (mul_le_mul_right (U*U) ref)
  have hH : Γ ⊢[PRAAx] le one H := by ipra_pos using [H]
  suffices read : Γ ⊢[PRAAx] (((num 6*C)*(t*t))*(U*U))*H ≐ (num 6*t*t*Y)*t by
    have increased := mul_le_mul_left (((num 6*C)*(t*t))*(U*U)) hH
    exact le_trans budget (le_congr (Common.mul_one_right _) read increased)
  have pow : Γ ⊢[PRAAx] (t*t)*U ≐ pw t (num 5) := by unfold U; ipra_pow_eq
  have intermediate : Γ ⊢[PRAAx] (((num 6*C)*(t*t))*(U*U))*H ≐ (num 6*t*t*(C*H*((t*t)*U)))*t := by
    unfold U
    ipra_ring
  exact intermediate.eqTrans (congrMul (congrMul (.eqRefl (num 6*t*t)) (congrMul (.eqRefl (C*H)) pow)) (.eqRefl t))

#print axioms initial_rows_budget

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaOrdinaryHorizontalBudget
