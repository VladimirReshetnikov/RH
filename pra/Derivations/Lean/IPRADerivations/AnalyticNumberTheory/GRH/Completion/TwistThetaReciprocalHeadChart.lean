import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonChartSchedule

/-! The reciprocal head seam is an exact address on the common time
mesh. Its existence follows from the coefficient factorial and the
existing conductor guard. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalHeadChart

open_ipra
open LeanProofs.IPRA.Analysis
open TwistThetaCommonChartMesh (rightMesh)
open TwistThetaCommonChartSchedule (appendedColumns columns right_even_column_cut)
open TwistThetaRightCommonInterval (fineStart)
open TwistThetaTruncationGrid (coefficientCutoff)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The selected conductor bound puts the entire seam divisor into the
coefficient factorial, independently of the added accuracy columns. -/
theorem seam_divisor_in_columns (t P accuracy : PTm n)
    (ht : Γ ⊢[PRAAx] le one t) (conductor : Γ ⊢[PRAAx] le P (t*t)) :
    Γ ⊢[PRAAx] le (num 16*P) (columns t accuracy) := by
  have room : Γ ⊢[PRAAx] le (num 16*(t*t)) (coefficientCutoff t) := by
    ipra_le! with [ht] using [coefficientCutoff]
  exact le_trans (mul_le_mul_left (num 16) conductor)
    (le_trans room (le_add_right (coefficientCutoff t) (appendedColumns accuracy)))

/-- The positive cut at time 1/(16P) uses an exact integer address. -/
theorem common_head_cut (C E T K D eulerMesh P : PTm n)
    (hP : Γ ⊢[PRAAx] le one P) (hC : Γ ⊢[PRAAx] le (num 16*P) C)
    (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le one T)
    (hK : Γ ⊢[PRAAx] le one K) (hEuler : Γ ⊢[PRAAx] le one eulerMesh) :
    let V := E*fineStart C (rightMesh T K D eulerMesh)
    let A := quo V (num 16*P)
    Γ ⊢[PRAAx] le one A ⋏ (num 16*(P*A) ≐ V) := by
  intro V A
  let b := num 16*P
  let i := pred b
  have hb : Γ ⊢[PRAAx] le one b := by ipra_pos with [hP] using [b]
  have atB := Common.pos_of_one_le hb
  have inside : Γ ⊢[PRAAx] lt i C := lt_of_lt_of_le (Common.pred_lt atB) hC
  let J := TwistThetaCommonChartMesh.halfColumnCut C E T K D eulerMesh i
  ipra_rcases (right_even_column_cut C E T K D eulerMesh i inside hE hT hK hEuler) as ⟨hJ, product, _⟩
  have whole := (congrMul atB (.eqRefl (two*J))).eqTrans product
  have read : Γ ⊢[PRAAx] A ≐ two*J := Division.quo_eq_mul atB whole.eqSymm
  have positive : Γ ⊢[PRAAx] le one (two*J) := by ipra_pos with [hJ]
  have unfoldCut : Γ ⊢[PRAAx] num 16*(P*A) ≐ b*A := by
    unfold b
    ipra_ring
  exact .andI (le_congr (.eqRefl one) read.eqSymm positive)
    (unfoldCut.eqTrans ((congrMul (.eqRefl b) read).eqTrans whole))

/-- A prefix ending before the ordinary detector begins has either an
exact head and compact division, or lies entirely in the reflected
high-time range. -/
theorem prefix_ranges (I A V T P : PTm n)
    (below : Γ ⊢[PRAAx] le (I*T) V) (seam : Γ ⊢[PRAAx] num 16*(P*A) ≐ V) :
    let L := monus I A
    Γ ⊢[PRAAx] le (num 16*(P*I)) V ⋎ ((A+L ≐ I) ⋏ le ((A+L)*T) V) := by
  intro L
  ipra_cases le_total I A as [before, after] with [below, seam]
  · exact .orI₁ (le_congr (.eqRefl _) seam (mul_le_mul_left (num 16) (mul_le_mul_left P before)))
  · have split := (eq_add_of_le after).eqSymm
    exact .orI₂ (.andI split (le_congr (congrMul split (.eqRefl T)).eqSymm (.eqRefl _) below))

/-- If 1/T is already before the reciprocal seam, no compact portion
is needed, including at equality of the two time bounds. -/
theorem all_high_of_cutoff (I V T P : PTm n)
    (below : Γ ⊢[PRAAx] le (I*T) V) (head : Γ ⊢[PRAAx] le (num 16*P) T) :
    Γ ⊢[PRAAx] le (num 16*(P*I)) V :=
  le_trans (le_congr (by ipra_ring) (.eqRefl _) (mul_le_mul_left I head)) below

#print axioms common_head_cut
#print axioms prefix_ranges
#print axioms all_high_of_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaReciprocalHeadChart
