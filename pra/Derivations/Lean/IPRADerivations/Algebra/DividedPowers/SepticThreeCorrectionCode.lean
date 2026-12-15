import IPRADerivations.Algebra.DividedPowers.SepticThreeInteger

/-! # Exact representative of the rescaled quadratic numerator at three -/

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic (primePowerInverse)
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

/-- Use a one-entry table to read the constant even if the original
truncation was empty. Both representatives are fixed by the unit. -/
theorem septic_three_correction_code (k : PTm n)
    (hq : c.q = pw (num 3) k) (hk : Γ ⊢[PRAAx] le one k) :
    let j := primePowerInverse (num 3) k (num 32)
    let K := septicThreeRadical c.q c.F c.R c.S j k
    let z := septicThreeFourth c.q c.F c.R c.S j k
    let h := septicThreeWeight c.q c.F c.R c.S K k
    Γ ⊢[PRAAx] coeffMul c.q c.F c.R c.S (coeffPower c.q c.F c.R c.S z two) h ≐
      pairImage c.q c.F c.R c.S (pairT (num 6) zero) := by
  intro j K z h
  let d := atLength c one
  refine ((FixedCoefficient.power d z two).mul h).eq_of_constant
    (pair_image_fixed d (pairT (num 6) zero)) (le_refl one) ?_
  have scale : constantTable d z ^ 2 * constantTable d h = 6 :=
    (septic_three_scale d k hq hk).2.2
  rw [constant_table_mul,show (two : PTm n) = num 2 from rfl,
    constant_table_power_num,scale,pair_image_value]
  change (6 : Carrier d) = tableScalar d (num 6) - tableScalar d (num 0)
  rw [table_scalar_num,table_scalar_num]
  norm_num

#print axioms septic_three_correction_code

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
