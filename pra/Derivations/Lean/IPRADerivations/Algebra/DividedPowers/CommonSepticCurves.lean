import IPRADerivations.Algebra.DividedPowers.NilpotentSquareRoot
import IPRADerivations.Algebra.DividedPowers.TableHalving
import IPRADerivations.Algebra.DividedPowers.NumeralNorm

/-! # Construct both curve coefficients from a common parameter

Assume T⁴ = −7 and η⁴ = −1. Put ρ = T² and K = η²ρ. Lift
the new coefficient and a root v of −3 by the same iteration.
Then A = η³ T v has A² = 3K in the old chart. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open Coefficients
open LeanProofs.IPRA.PTm (num)

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}
variable (c : TableContext Γ)

theorem common_septic_curves (T η j k : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (div : Γ ⊢[PRAAx] dvd c.q (pw (num 7) k))
    (root :
      let ρ := coeffPower c.q c.F c.R c.S T two
      Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S ρ two ≐
        coeffScale c.q c.F (num 7) (coeffScale c.q c.F (pred c.q) (coeffUnit c.q c.F c.R c.S)))
    (eta : constantTable c η ^ 4 = -1) :
    let L := coeffScale c.q c.F
    let U := coeffUnit c.q c.F c.R c.S
    let P := coeffPower c.q c.F c.R c.S
    let M := coeffMul c.q c.F c.R c.S
    let ρ := P T two
    let K := M (P η two) ρ
    let lift z := squareLift c.q c.F c.R c.S ρ z j (k*two)
    let v := lift (L (pred c.q) (L two ρ))
    let A := M (M (P η (num 3)) T) v
    let a := lift (coeffAdd c.q c.F (L (num 3) U) ρ)
    constantTable c ρ ^ 2 = -7 ∧
      2 * constantTable c a ^ 2 = 15 - 3 * constantTable c ρ ∧
      constantTable c A ^ 2 = 3 * constantTable c K ∧
      constantTable c η ^ 2 * constantTable c K = -constantTable c ρ := by
  intro L U P M ρ K lift v A a
  have nil := root_power_nilpotent c ρ (num 7) _ k root div
  have negate (x : PTm n) : constantTable c (coeffScale c.q c.F (pred c.q) x) = -constantTable c x :=
    of_table_const_neg c x
  have sq : constantTable c ρ ^ 2 = -7 := by
    rw [← constant_table_power_two,constant_table_congr c root,constant_table_scale,
      negate,constant_table_one,table_scalar_num]
    norm_num
  have hv : constantTable c v ^ 2 = -3 := by
    apply table_two_cancel c odd
    unfold v lift L
    rw [constant_square_lift c _ _ _ _ inv nil,negate,constant_table_two]
    linear_combination 2 * sq
  have hk : constantTable c K = constantTable c η ^ 2 * constantTable c ρ := by
    unfold K M P
    rw [constant_table_mul,constant_table_power_two]
  refine ⟨sq,?_,?_,?_⟩
  · unfold a lift L U
    rw [constant_square_lift c _ _ _ _ inv nil,constant_table_add,constant_table_scale,
      constant_table_one,table_scalar_num]
    norm_num
    linear_combination -sq
  · unfold A M P
    rw [constant_table_mul,constant_table_mul,constant_table_power_num,hk,mul_pow,mul_pow,hv]
    have ep : constantTable c ρ = constantTable c T ^ 2 := constant_table_power_two c T
    rw [ep]
    linear_combination -3 * constantTable c η ^ 2 * constantTable c T ^ 2 * eta
  · rw [hk]
    linear_combination constantTable c ρ * eta

#print axioms common_septic_curves

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
