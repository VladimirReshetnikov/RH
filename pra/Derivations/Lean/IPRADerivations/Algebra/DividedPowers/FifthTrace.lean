import IPRADerivations.Algebra.DividedPowers.ShiftedSquareUnits
import IPRADerivations.Algebra.DividedPowers.ShiftedPower

/-! # The quadratic trace of a fifth root at three

Use X⁸ = −3/2 and Y² = X − 1. The difference 5 − Y² is
X times −(1 + 4X⁷). Lift Y along X, retaining the correction
for the second quadratic equation. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

def fifthTraceStep (q F R S X Y j N : PTm n) :=
  let B := coeffScale q F (num 4) (coeffPower q F R S X (num 7))
  let A := coeffScale q F (pred q) (coeffAdd q F (coeffUnit q F R S) B)
  rootAdjustment q F R S X Y (firstSquareInverse q F R S X N) A j N
omit [Coefficients] [ModularCoefficients] in
ipra_subst fifthTraceStep [subst_coeffScale,subst_coeffPower,subst_coeffAdd,subst_coeffUnit,
  subst_rootAdjustment,subst_firstSquareInverse]

def fifthTrace (q F R S X Y j N : PTm n) :=
  let H := fifthTraceStep q F R S X Y j N
  let B := coeffAdd q F Y (coeffMul q F R S X H)
  coeffScale q F (halfUnit q)
    (coeffAdd q F B (coeffScale q F (pred q) (coeffUnit q F R S)))
omit [Coefficients] [ModularCoefficients] in
ipra_subst fifthTrace [subst_fifthTraceStep,subst_coeffScale,subst_halfUnit,subst_coeffAdd,
  subst_coeffUnit,subst_coeffMul]

theorem fifth_trace (X Y j N : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X N ≐ coeffZero c.q c.F)
    (hx : 2 * constantTable c X ^ 8 = -3)
    (hy : constantTable c Y ^ 2 = constantTable c X - 1) :
    let H := constantTable c (fifthTraceStep c.q c.F c.R c.S X Y j N)
    let a := constantTable c (fifthTrace c.q c.F c.R c.S X Y j N)
    2 * a + 1 = constantTable c Y + constantTable c X * H ∧ a ^ 2 + a = 1 := by
  intro H a
  let B := coeffScale c.q c.F (num 4) (coeffPower c.q c.F c.R c.S X (num 7))
  let A := coeffScale c.q c.F (pred c.q) (coeffAdd c.q c.F (coeffUnit c.q c.F c.R c.S) B)
  have ha : 2 * a + 1 = constantTable c Y + constantTable c X * H := by
    unfold a fifthTrace
    rw [table_double_half c odd,constant_table_add,constant_negative_scale,constant_table_one,
      constant_table_add,constant_table_mul]
    unfold H
    ring
  have hA : constantTable c A = -(1 + 4 * constantTable c X ^ 7) := by
    unfold A B
    rw [constant_negative_scale,constant_table_add,constant_table_one,constant_table_scale,
      table_scalar_num,constant_table_power_num]
    norm_num
  have lift : (constantTable c Y + constantTable c X * H) ^ 2 =
      constantTable c Y ^ 2 + constantTable c X * constantTable c A :=
    square_perturbation c X Y (firstSquareInverse c.q c.F c.R c.S X N) A j N odd inv nil
      (by rw [hy]; exact first_square_inverse c X N nil)
  rw [← ha,hA,hy] at lift
  refine ⟨ha,?_⟩
  apply table_two_cancel c odd
  apply table_two_cancel c odd
  linear_combination lift - 2 * hx

#print axioms fifth_trace

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
