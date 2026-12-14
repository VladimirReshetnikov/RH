import IPRADerivations.Algebra.DividedPowers.SepticThreeLifts
import IPRADerivations.Algebra.DividedPowers.NumeralNorm

/-! # The curve coefficient in the packet with 2X⁸ = −3

Write v² = 2s with s² = 7. Take K = −s and a = X⁴v.
The equation a² = 3K gives the fourth power 63 used in the
ninth derivative comparison. -/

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

def septicThreeCoefficient (q F R S X j i : PTm n) :=
  coeffMul q F R S (coeffPower q F R S X (num 4)) (septicThreeFourth q F R S j i)
omit [Coefficients] [ModularCoefficients] in
ipra_subst septicThreeCoefficient [subst_coeffMul,subst_coeffPower,subst_septicThreeFourth]

def septicThreeRadical (q F R S j i : PTm n) :=
  coeffScale q F (pred q) (septicThreeRoot q F R S j i)
omit [Coefficients] [ModularCoefficients] in
ipra_subst septicThreeRadical [subst_coeffScale,subst_septicThreeRoot]

theorem septic_three_curve (X j i : PTm n)
    (odd : Γ ⊢[PRAAx] rem c.q two ≐ one)
    (inv : Γ ⊢[PRAAx] rem (j * num 32) c.q ≐ one)
    (nil : let p := coeffScale c.q c.F (num 3) (coeffUnit c.q c.F c.R c.S)
      Γ ⊢[PRAAx] coeffPower c.q c.F c.R c.S p i ≐ coeffZero c.q c.F)
    (hx : 2 * constantTable c X ^ 8 = -3) :
    let a := constantTable c (septicThreeCoefficient c.q c.F c.R c.S X j i)
    let K := constantTable c (septicThreeRadical c.q c.F c.R c.S j i)
    K ^ 2 = 7 ∧ a ^ 2 = 3 * K ∧ a ^ 4 = 63 := by
  intro a K
  let s := constantTable c (septicThreeRoot c.q c.F c.R c.S j i)
  have hk : K = -s := of_table_const_neg c _
  obtain ⟨hs,hv,_⟩ := septic_three_lifts c j i odd inv nil
  have sq : K ^ 2 = 7 := by rw [hk,neg_sq]; exact hs
  have curve : a ^ 2 = 3 * K := by
    unfold a septicThreeCoefficient
    rw [constant_table_mul,constant_table_power_num,mul_pow,hv,hk]
    unfold s
    linear_combination constantTable c (septicThreeRoot c.q c.F c.R c.S j i) * hx
  exact ⟨sq,curve,by linear_combination (a ^ 2 + 3 * K) * curve + 9 * sq⟩

#print axioms septic_three_curve

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
