import IPRADerivations.Algebra.DividedPowers.TableLinearUniqueness
import Mathlib.Tactic.LinearCombination

/-! # Integrating a logarithmic derivative identity in divided powers

A cleared second derivative identity first implies D Q + D′ = 0.
It then follows that L and F D have the same initial value and
satisfy the same linear equation. Neither step divides by D. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers.TableRing

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Combinatorics.BellBounds (binom_zero')
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem table_mul_at_zero (q F R S M A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hM : Γ ⊢[PRAAx] le one M) :
    Γ ⊢[PRAAx] entry (tableMul q F R S M A B) zero ≐
      coeffMul q F R S (entry A zero) (entry B zero) := by
  refine (table_mul_at _ _ _ _ _ _ _ _ hM).eqTrans ?_
  unfold binomialConvolution
  ipra_rw [coeff_sum_succ,coeff_sum_zero,binomial_cross_at,monus_zero,binom_zero']
    using [subst_coeffAdd,subst_coeffScale,subst_coeffMul,subst_inst2]
  refine (sum_congr _ _ (.eqRefl _) (one_product _ _ _ _ _ _ hq)).eqTrans ?_
  exact (zero_add_product _ _ _ _ _ _ hq).eqTrans
    (mul_pair_congr _ _ _ _ (jet_entry _ _) (jet_entry _ _))

variable [ModularCoefficients] (c : TableContext Γ)

theorem table_log_derivative_zero (D dD Q : PTm n) (dQ ddD : Carrier c)
    (hD : Γ ⊢[PRAAx] entry D zero ≐ coeffUnit c.q c.F c.R c.S)
    (hdD : Γ ⊢[PRAAx] entry dD zero ≐ coeffZero c.q c.F)
    (hQ : Γ ⊢[PRAAx] entry Q zero ≐ coeffZero c.q c.F)
    (sD : slope c D = ofTable c dD) (sdD : slope c dD = ddD) (sQ : slope c Q = dQ)
    (hlog : ofTable c D * ddD - (ofTable c dD) ^ 2 = -(ofTable c D) ^ 2 * dQ) :
    ofTable c D * ofTable c Q + ofTable c dD = 0 := by
  let M := succ c.N
  let E := jetAdd c.q c.F M (tableMul c.q c.F c.R c.S M D Q) dD
  have pos := Common.one_le_succ (Γ := Γ) c.N
  have len := le_succ_self (Γ := Γ) c.N
  have hE : Γ ⊢[PRAAx] entry E zero ≐ coeffZero c.q c.F := by
    refine (jet_add_at _ _ _ _ _ _ pos).eqTrans ((sum_congr _ _ ?_ hdD).eqTrans (empty_add_empty _ _))
    refine (table_mul_at_zero _ _ _ _ _ _ _ (table_modulus_pos c) pos).eqTrans ?_
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) hQ).eqTrans (empty_product _ _ _ _ _)
  have eq : ofTable c D * slope c E = ofTable c dD * ofTable c E := by
    unfold E
    rw [slope_add c _ _ _ (le_refl _), slope_mul c _ _ _ (le_refl _), sD, sdD, sQ,
      of_table_add_long c _ _ _ len, of_table_mul_long c _ _ _ len]
    linear_combination hlog
  have e := table_linear_zero c D E (ofTable c dD) hD hE eq
  have atN := congrArg (restrict (atLength c M) c.N len) e
  rw [restrict_table, map_zero] at atN
  change ofTable c E = 0 at atN
  unfold E at atN
  rw [of_table_add_long c _ _ _ len, of_table_mul_long c _ _ _ len] at atN
  exact atN

theorem table_log_derivative (D dD Q L F : PTm n) (g dQ ddD : Carrier c)
    (hD : Γ ⊢[PRAAx] entry D zero ≐ coeffUnit c.q c.F c.R c.S)
    (hdD : Γ ⊢[PRAAx] entry dD zero ≐ coeffZero c.q c.F)
    (hQ : Γ ⊢[PRAAx] entry Q zero ≐ coeffZero c.q c.F)
    (hL : Γ ⊢[PRAAx] entry L zero ≐ coeffUnit c.q c.F c.R c.S)
    (hF : Γ ⊢[PRAAx] entry F zero ≐ coeffUnit c.q c.F c.R c.S)
    (sD : slope c D = ofTable c dD) (sdD : slope c dD = ddD) (sQ : slope c Q = dQ)
    (hlog : ofTable c D * ddD - (ofTable c dD) ^ 2 = -(ofTable c D) ^ 2 * dQ)
    (sL : slope c L = (g - ofTable c Q) * ofTable c L)
    (sF : slope c F = g * ofTable c F) :
    let j := ofTable (atLength c (succ c.N))
    j L = j F * j D := by
  have rel := table_log_derivative_zero c D dD Q dQ ddD hD hdD hQ sD sdD sQ hlog
  let U := tableMul c.q c.F c.R c.S (succ c.N) F D
  have hU : Γ ⊢[PRAAx] entry U zero ≐ coeffUnit c.q c.F c.R c.S := by
    refine (table_mul_at_zero _ _ _ _ _ _ _ (table_modulus_pos c) (Common.one_le_succ _)).eqTrans ?_
    exact (mul_pair_congr _ _ _ _ hF hD).eqTrans (unit_square _ _ _ _ c.hq c.hF c.hR)
  refine table_linear_eq c L U _ hL hU sL ?_
  unfold U
  rw [slope_mul c _ _ _ (le_refl _), sF, sD, of_table_mul_long c _ _ _ (le_succ_self _)]
  linear_combination ofTable c F * rel

#print axioms table_mul_at_zero
#print axioms table_log_derivative_zero
#print axioms table_log_derivative

end LeanProofs.IPRA.Algebra.DividedPowers.TableRing
