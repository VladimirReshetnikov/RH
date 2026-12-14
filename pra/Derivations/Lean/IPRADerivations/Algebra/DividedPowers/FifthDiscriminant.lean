import IPRADerivations.Algebra.DividedPowers.FifthTrace

/-! # Lift the discriminant of the fifth-root quadratic

With 2a + 1 = Y + XH and 2X⁸ = −3, the difference
(a² − 4) − (Y − 1) is X times X⁷(1 + Y) − H/2.
This produces a square root starting at Z, with Z² = Y − 1. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

def fifthDiscriminantGap (q F R S X Y H : PTm n) :=
  let U := coeffUnit q F R S
  let B := coeffMul q F R S (coeffPower q F R S X (num 7)) (coeffAdd q F U Y)
  coeffAdd q F B (coeffScale q F (pred q) (coeffScale q F (halfUnit q) H))
omit [Coefficients] [ModularCoefficients] in
ipra_subst fifthDiscriminantGap [subst_coeffUnit,subst_coeffMul,subst_coeffPower,subst_coeffAdd,
  subst_coeffScale,subst_halfUnit]

def fifthDiscriminantRoot (q F R S X Y Z j N : PTm n) :=
  let H := fifthTraceStep q F R S X Y j N
  let V := nextSquareInverse q F R S X Y N
  let A := fifthDiscriminantGap q F R S X Y H
  coeffAdd q F Z (coeffMul q F R S X (rootAdjustment q F R S X Z V A j N))
omit [Coefficients] [ModularCoefficients] in
ipra_subst fifthDiscriminantRoot [subst_coeffAdd,subst_coeffMul,subst_fifthTraceStep,
  subst_nextSquareInverse,subst_fifthDiscriminantGap,subst_rootAdjustment]

theorem fifth_discriminant (X Y Z j N : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X N ≐ coeffZero c.q c.F)
    (hx : 2 * constantTable c X ^ 8 = -3)
    (hy : constantTable c Y ^ 2 = constantTable c X - 1)
    (hz : constantTable c Z ^ 2 = constantTable c Y - 1) :
    let a := constantTable c (fifthTrace c.q c.F c.R c.S X Y j N)
    let b := constantTable c (fifthDiscriminantRoot c.q c.F c.R c.S X Y Z j N)
    a ^ 2 + a = 1 ∧ b ^ 2 = a ^ 2 - 4 := by
  intro a b
  let H := fifthTraceStep c.q c.F c.R c.S X Y j N
  let A := fifthDiscriminantGap c.q c.F c.R c.S X Y H
  let V := nextSquareInverse c.q c.F c.R c.S X Y N
  have trace : 2 * a + 1 = constantTable c Y + constantTable c X * constantTable c H ∧
      a ^ 2 + a = 1 := fifth_trace c X Y j N odd inv nil hx hy
  have gap : 2 * constantTable c A =
      2 * constantTable c X ^ 7 * (1 + constantTable c Y) - constantTable c H := by
    unfold A fifthDiscriminantGap
    rw [constant_table_add,constant_negative_scale,constant_table_mul,constant_table_power_num,
      constant_table_add,constant_table_one]
    linear_combination -table_double_half c odd H
  have lift : b ^ 2 = constantTable c Z ^ 2 + constantTable c X * constantTable c A := by
    unfold b fifthDiscriminantRoot
    rw [constant_table_add,constant_table_mul]
    exact square_perturbation c X Z V A j N odd inv nil
      (by rw [hz]; exact next_square_inverse c X Y N odd nil hy)
  refine ⟨trace.2,?_⟩
  rw [lift,hz]
  apply table_two_cancel c odd
  linear_combination constantTable c X * gap + (1 + constantTable c Y) * hx +
    trace.1 - 2 * trace.2

#print axioms fifth_discriminant

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
