import IPRADerivations.AnalyticNumberTheory.GRH.Completion.MarginStepClosedForm

/-! A direct table floor at a node also establishes the closed
determinant margin at that node. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealStaticMargin

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianRationalHorner (evaluate)
open GaussianRationalLowerBounds (lower)
open JoinNoGoOrder (lower_mono)
open MarginStepClosedForm (closedNum closedDen closed_num_at closed_den_at
  marginNum marginDen margin_den_positive)
open MarginStepInduction (marginAt)
open MarginStepPropagation (tableValue table_value_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem from_floor (P a D Gn Gd Dc A E M : PTm 1) (c : PTm 2) (i x : PTm n)
    (hD : Γ ⊢[PRAAx] le one (inst1 D x)) (hGd : Γ ⊢[PRAAx] le one (inst1 Gd x))
    (hE : Γ ⊢[PRAAx] le one (inst1 E x))
    (floor : Γ ⊢[PRAAx] lower (evaluate (inst1 P x) (inst2 c i x)) (inst1 a x) (inst1 D x)) :
    Γ ⊢[PRAAx] marginAt (tableValue P c) (closedNum a D Gn Gd Dc A E M) (closedDen D Gd E) i x := by
  unfold marginAt
  rw [table_value_at,closed_num_at,closed_den_at]
  refine lower_mono _ _ _ _ _ hD (margin_den_positive _ _ _ _ hD hGd hE) floor ?_
  let e := inst1 E x*inst1 E x
  have power : Γ ⊢[PRAAx] le (pw (monus (inst1 Gd x) (inst1 Gn x)*e) i) (pw (inst1 Gd x*e) i) := by
    exact pw_le_pw i (mul_le_mul_right e (Common.monus_le_self (inst1 Gd x) (inst1 Gn x)))
  unfold marginNum marginDen
  ipra_le! with [mul_le_mul_right (inst1 D x*inst1 a x*e) power, Common.monus_le_self
    (inst1 a x*pw (monus (inst1 Gd x) (inst1 Gn x)*e) i*e)
    (i*(num 8*(inst1 Dc x*inst1 Dc x*inst1 M x)*(inst1 A x*inst1 A x))*inst1 D x*
      pw (inst1 Gd x*e) i)] using [e]

#print axioms from_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourRealStaticMargin
