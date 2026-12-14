import IPRADerivations.Algebra.DividedPowers.FifthDiscriminant

/-! # A fifth root from the trace and discriminant

Solve w² − aw + 1 = 0 using only halving. Multiplication by
the conjugate quadratic gives the entire cyclotomic sum. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.PTm (num)
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (halfUnit subst_halfUnit)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

def fifthLift (q F R S X Y Z j N : PTm n) :=
  let a := fifthTrace q F R S X Y j N
  let b := fifthDiscriminantRoot q F R S X Y Z j N
  coeffScale q F (halfUnit q) (coeffAdd q F a b)
omit [Coefficients] [ModularCoefficients] in
ipra_subst fifthLift [subst_fifthTrace,subst_fifthDiscriminantRoot,subst_coeffScale,
  subst_halfUnit,subst_coeffAdd]

theorem fifth_lift (X Y Z j N : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (nil : Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S X N ≐ coeffZero c.q c.F)
    (hx : 2 * constantTable c X ^ 8 = -3)
    (hy : constantTable c Y ^ 2 = constantTable c X - 1)
    (hz : constantTable c Z ^ 2 = constantTable c Y - 1) :
    let w := constantTable c (fifthLift c.q c.F c.R c.S X Y Z j N)
    1 + w + w ^ 2 + w ^ 3 + w ^ 4 = 0 := by
  intro w
  let a := constantTable c (fifthTrace c.q c.F c.R c.S X Y j N)
  let b := constantTable c (fifthDiscriminantRoot c.q c.F c.R c.S X Y Z j N)
  have h : a ^ 2 + a = 1 ∧ b ^ 2 = a ^ 2 - 4 := fifth_discriminant c X Y Z j N odd inv nil hx hy hz
  have hw : 2 * w = a + b := (table_double_half c odd _).trans (constant_table_add c _ _)
  have quad : w ^ 2 - a * w + 1 = 0 := by
    apply table_two_cancel c odd
    apply table_two_cancel c odd
    linear_combination (2 * w - a + b) * hw + h.2
  linear_combination (w ^ 2 + (a + 1) * w + 1) * quad + w ^ 2 * h.1

theorem fifth_power (W : PTm n) (hn : Γ ⊢[PRAAx] le one c.N)
    (h : let w := constantTable c W
      1 + w + w ^ 2 + w ^ 3 + w ^ 4 = 0) :
    Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S W (num 5) ≐ coeffUnit c.q c.F c.R c.S := by
  refine constant_power_exact c W _ 5 hn (unit_square _ _ _ _ c.hq c.hF c.hR) ?_
  rw [constant_table_one]
  dsimp only at h
  linear_combination (constantTable c W - 1) * h

#print axioms fifth_lift
#print axioms fifth_power

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
