import IPRADerivations.Algebra.DividedPowers.TableChainRule

/-! # Quadratic polynomials in the divided-power table ring

The three ordinary coefficient rows of A give the value of the
quadratic and the two rows of its formal derivative. Read both at
the shorter precision used in the chain rule. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)} (c : TableContext Γ)

private theorem of_table_eval_step (x A i : PTm n) :
    let t := ofTable c
    let r := jetConst c.q c.F c.N (entry A (succ i))
    let E d := evalTable c.q c.F c.R c.S d (succ c.N) x A
    let p := tablePower c.q c.F c.R c.S (succ c.N) x i
    t (E (succ i)) = t (E i) + t r * (t p * t x) := by
  dsimp only [evalTable]
  rw [of_table_congr c (table_taylor_succ _ _ _ _ _ _ _ _), of_table_add_long c _ _ _ (le_succ_self _),
    of_table_act_long c _ _ _ (le_succ_self _), of_table_congr c (table_power_succ _ _ _ _ _ _ _),
    of_table_mul_long c _ _ _ (le_succ_self _)]

private theorem of_table_derivative_row (A i : PTm n) (hi : Γ ⊢[PRAAx] lt i two) :
    let Z := jetConst c.q c.F c.N
    ofTable c (Z (entry (polyDerivative c.q c.F two A) i)) =
      ofTable c (Z (coeffScale c.q c.F (succ i) (entry A (succ i)))) := by
  apply of_table_congr
  ipra_rw [poly_derivative_at _ _ _ _ _ hi] using [subst_jetConst]

variable [ModularCoefficients]

theorem of_table_affine (x A : PTm n) :
    let t := ofTable c
    let r i := t (jetConst c.q c.F c.N (entry A i))
    t (evalTable c.q c.F c.R c.S one (succ c.N) x A) = r zero + r one * t x := by
  dsimp only
  rw [show (one : PTm n) = succ zero from rfl, of_table_eval_step,
    of_table_congr c (table_power_zero _ _ _ _ _ _), of_table_unit_long c _ (le_succ_self _),
    _root_.one_mul]
  unfold evalTable
  rw [of_table_congr c (table_taylor_succ _ _ _ _ _ _ _ _), of_table_add_long c _ _ _ (le_succ_self _),
    of_table_congr c (table_taylor_zero _ _ _ _ _ _ _), of_table_zero_long c _ (le_succ_self _),
    of_table_act_long c _ _ _ (le_succ_self _), of_table_congr c (table_power_zero _ _ _ _ _ _),
    of_table_unit_long c _ (le_succ_self _), _root_.mul_one, _root_.zero_add]

theorem of_table_quadratic (x A : PTm n) :
    let t := ofTable c
    let r i := t (jetConst c.q c.F c.N (entry A i))
    t (evalTable c.q c.F c.R c.S two (succ c.N) x A) = r zero + r one * t x + r two * t x ^ 2 := by
  dsimp only
  rw [show (two : PTm n) = succ one from rfl, of_table_eval_step, of_table_affine,
    of_table_congr c (table_power_succ _ _ _ _ _ _ zero), of_table_mul_long c _ _ _ (le_succ_self _),
    of_table_congr c (table_power_zero _ _ _ _ _ _), of_table_unit_long c _ (le_succ_self _),
    _root_.one_mul, pow_two]

theorem of_table_quadratic_derivative (x A : PTm n) :
    let t := ofTable c
    let r i := t (jetConst c.q c.F c.N (entry A i))
    t (evalTable c.q c.F c.R c.S one (succ c.N) x (polyDerivative c.q c.F two A)) =
      r one + 2 * r two * t x := by
  dsimp only
  rw [of_table_affine]
  dsimp only
  rw [of_table_derivative_row c A zero Common.one_le_two,
    of_table_derivative_row c A one (le_refl two), show succ (zero : PTm n) = one from rfl,
    of_table_const_scale_succ c one, of_table_const_scale_one, of_table_const_scale_one,
    _root_.two_mul]

#print axioms of_table_affine
#print axioms of_table_quadratic
#print axioms of_table_quadratic_derivative

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
