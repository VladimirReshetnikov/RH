import IPRADerivations.Algebra.DividedPowers.SquarePerturbation
import IPRADerivations.Algebra.FiniteSeries.ScalarNilpotence

/-! # Invert the squares in a chain of two quadratic extensions

For Y² = X − 1 and Z² = Y − 1 with X nilpotent, use the finite
geometric sums in X and X/2. Multiplying by Y + 1 changes the
second denominator to X − 2. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

def firstSquareInverse (q F R S X N : PTm n) :=
  coeffScale q F (pred q) (geometric q F R S X N)
omit [Coefficients] [ModularCoefficients] in
ipra_subst firstSquareInverse [subst_coeffScale,subst_geometric]

def nextSquareInverse (q F R S X Y N : PTm n) :=
  let H := coeffScale q F (halfUnit q) X
  let U := coeffUnit q F R S
  coeffScale q F (halfUnit q)
    (coeffMul q F R S (coeffAdd q F Y U) (firstSquareInverse q F R S H N))
omit [Coefficients] [ModularCoefficients] in
ipra_subst nextSquareInverse [subst_coeffScale,subst_halfUnit,subst_coeffMul,subst_coeffAdd,
  subst_coeffUnit,subst_firstSquareInverse]

theorem first_square_inverse (X N : PTm n)
    (nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X N ≐ coeffZero c.q c.F) :
    (constantTable c X - 1) * constantTable c (firstSquareInverse c.q c.F c.R c.S X N) = 1 := by
  unfold firstSquareInverse
  rw [constant_negative_scale]
  linear_combination constant_geometric c X N nil

theorem next_square_inverse (X Y N : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X N ≐ coeffZero c.q c.F)
    (hY : constantTable c Y ^ 2 = constantTable c X - 1) :
    (constantTable c Y - 1) * constantTable c (nextSquareInverse c.q c.F c.R c.S X Y N) = 1 := by
  let H := coeffScale c.q c.F (halfUnit c.q) X
  let V := firstSquareInverse c.q c.F c.R c.S H N
  let B := nextSquareInverse c.q c.F c.R c.S X Y N
  have nil' : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S H N ≐ coeffZero c.q c.F :=
    (coeff_power_scaled _ _ _ _ _ _ _ c.hq c.hF c.hR).eqTrans
      ((scalar_right_congr _ _ _ nil).eqTrans (scalar_zero_vec _ _ _))
  have hV : (constantTable c H - 1) * constantTable c V = 1 := first_square_inverse c H N nil'
  have hB : 2 * constantTable c B = (constantTable c Y + 1) * constantTable c V := by
    unfold B nextSquareInverse
    rw [table_double_half c odd,constant_table_mul,constant_table_add,constant_table_one]
  have hH : 2 * constantTable c H = constantTable c X := table_double_half c odd X
  change (constantTable c Y - 1) * constantTable c B = _
  apply table_two_cancel c odd
  linear_combination (constantTable c Y - 1) * hB + constantTable c V * hY -
    constantTable c V * hH + 2 * hV

#print axioms first_square_inverse
#print axioms next_square_inverse

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
