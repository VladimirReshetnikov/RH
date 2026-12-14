import IPRADerivations.Algebra.DividedPowers.TableAffineRows
import IPRADerivations.Algebra.FiniteSeries.TwistSeeds

/-! # Checking an inverse norm on constant tables

At fixed numerals p and c, a polynomial identity for the norm
in the ring of constant tables yields the exact coefficient test.
Multiplying the error by the unit permits an arbitrary input code. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.PTm (num)
open Coefficients

variable [Coefficients] [ModularCoefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem constant_table_power_num (d : TableContext Γ) (a : PTm n) (m : ℕ) :
    constantTable d (coeffPower d.q d.F d.R d.S a (num m)) = constantTable d a ^ m := by
  induction m with
  | zero =>
    change constantTable d (coeffPower _ _ _ _ a zero) = _
    rw [constant_table_congr d (coeff_power_zero _ _ _ _ _),constant_table_one,_root_.pow_zero]
  | succ j ih =>
    change constantTable d (coeffPower _ _ _ _ a (succ (num j))) = _
    rw [constant_table_congr d (coeff_power_succ _ _ _ _ _ _),constant_table_mul,ih,_root_.pow_succ]

theorem numeral_inverse_norm (p c : ℕ) (k F R S Z V : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw (num p) k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw (num p) k) F))
    (law : let d : TableContext Γ := ⟨pw (num p) k, F, R, S, one, hq, hF, hR⟩
      constantTable d Z ^ (p+1) * (c : Carrier d) = 1 + (p : Carrier d) * constantTable d V) :
    let q := pw (num p) k
    Γ ⊢[PRAAx] inverseNormResidue (num p) k F R S Z (num c)
      (coeffMul q F R S (coeffUnit q F R S) V) := by
  let q := pw (num p) k
  let U := coeffUnit q F R S
  let mul := coeffMul q F R S
  let d : TableContext Γ := ⟨q, F, R, S, one, hq, hF, hR⟩
  have pos := le_trans Common.one_le_two hq
  have fixed : Γ ⊢[PRAAx] mul U (mul U V) ≐ mul U V :=
    (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ (unit_square _ _ _ _ hq hF hR) (.eqRefl _))
  refine of_table_const_exact d (le_refl _) ?_ ?_ ?_
  · exact (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ (coeff_power_unit _ _ _ _ _ _ hq hF hR) (.eqRefl _))
  · refine (mul_add_vec _ _ _ _ _ _ _ pos).eqTrans (sum_congr _ _ (unit_square _ _ _ _ hq hF hR) ?_)
    exact (coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqTrans (scalar_right_congr _ _ _ fixed)
  · change constantTable d (coeffMul d.q d.F d.R d.S
      (coeffPower d.q d.F d.R d.S Z (num (p + 1))) (coeffScale d.q d.F (num c) (coeffUnit d.q d.F d.R d.S))) =
      constantTable d (coeffAdd d.q d.F (coeffUnit d.q d.F d.R d.S)
        (coeffScale d.q d.F (num p) (coeffMul d.q d.F d.R d.S (coeffUnit d.q d.F d.R d.S) V)))
    rw [constant_table_mul, constant_table_power_num, constant_table_scale_num, constant_table_add,
      constant_table_scale_num, constant_table_mul, constant_table_one, _root_.mul_one, _root_.one_mul]
    exact law

#print axioms constant_table_power_num
#print axioms numeral_inverse_norm

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
