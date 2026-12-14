import IPRADerivations.Algebra.DividedPowers.FifthRoot

/-! # Read the five-term sum as a coefficient equation

Use a normalized representative W and normalized powers.
Consequently equality in the table ring gives equality of
the packed vectors themselves. -/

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

def fifthCycle (q F R S W : PTm n) :=
  let P := coeffPower q F R S W
  let add := coeffAdd q F
  add (add (add (add (coeffUnit q F R S) W) (P (num 2))) (P (num 3))) (P (num 4))
omit [Coefficients] [ModularCoefficients] in
ipra_subst fifthCycle [subst_coeffPower,subst_coeffAdd,subst_coeffUnit]

theorem fifth_cycle (W : PTm n)
    (hn : Γ ⊢[PRAAx] le one c.N)
    (fixed : Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffUnit c.q c.F c.R c.S) W ≐ W)
    (h : let w := constantTable c W
      1 + w + w ^ 2 + w ^ 3 + w ^ 4 = 0) :
    Γ ⊢[PRAAx] fifthCycle c.q c.F c.R c.S W ≐ coeffZero c.q c.F := by
  let U := coeffUnit c.q c.F c.R c.S
  let M := coeffMul c.q c.F c.R c.S U
  have step {a b : PTm n} (ha : Γ ⊢[PRAAx] M a ≐ a) (hb : Γ ⊢[PRAAx] M b ≐ b) :
      Γ ⊢[PRAAx] M (coeffAdd c.q c.F a b) ≐ coeffAdd c.q c.F a b :=
    (mul_add_vec _ _ _ _ _ _ _ (table_modulus_pos c)).eqTrans (sum_congr _ _ ha hb)
  have power (i : PTm n) : Γ ⊢[PRAAx] M (coeffPower c.q c.F c.R c.S W i) ≐
      coeffPower c.q c.F c.R c.S W i := coeff_power_unit _ _ _ _ _ _ c.hq c.hF c.hR
  have base : Γ ⊢[PRAAx] M U ≐ U := unit_square _ _ _ _ c.hq c.hF c.hR
  refine of_table_const_exact c hn (step (step (step (step base fixed) (power (num 2)))
    (power (num 3))) (power (num 4))) (empty_product _ _ _ _ _) ?_
  change constantTable c (fifthCycle c.q c.F c.R c.S W) = constantTable c (coeffZero c.q c.F)
  simp only [fifthCycle,constant_table_add,constant_table_one,constant_table_power_num,constant_table_zero]
  exact h

#print axioms fifth_cycle

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
