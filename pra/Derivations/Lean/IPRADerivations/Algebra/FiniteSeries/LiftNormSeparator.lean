import IPRADerivations.Algebra.FiniteSeries.NumeralSeparator
import IPRADerivations.Algebra.FiniteSeries.ScalarSeparation
import IPRADerivations.Algebra.FiniteSeries.ScalarUnits

/-! # Separating the norm of a lifted coefficient

The inverse norm is a scalar Teichmüller lift. Its separation
descends to the norm by periodicity. At the prime 3 the norm test
alone gives separation at all nonzero exponents below 8. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.PTm (num)
open Primes (prime)
open ModularArithmetic (teichmuller_residue)
open LeanProofs.IPRA.Foundations.NumeralPrimes (prime_num num_lt)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_inverse_at_predecessor (q F R S A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hm : Γ ⊢[PRAAx] le one m)
    (period : Γ ⊢[PRAAx] coeffPower q F R S A m ≐ coeffUnit q F R S)
    (fix : Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) B ≐ B)
    (pair : Γ ⊢[PRAAx] coeffMul q F R S A B ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] coeffPower q F R S A (pred m) ≐ B := by
  have pos := le_trans Common.one_le_two hq
  have prod := (coeff_power_succ q F R S A (pred m) (Γ := Γ)).eqSymm.eqTrans
    ((coeff_power_congr _ _ _ _ (.eqRefl _) (Common.pos_of_one_le hm).eqSymm).eqTrans period)
  refine (coeff_power_unit _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans ?_
  refine (coeff_mul_comm _ _ _ _ _ _ pos hF).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl _) pair.eqSymm).eqTrans ?_
  exact (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
    ((mul_pair_congr _ _ _ _ prod (.eqRefl _)).eqTrans fix)

variable [ModularCoefficients]

theorem coeff_lift_inverse_norm (p k F R S Z c V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hc : Γ ⊢[PRAAx] neg (dvd p c))
    (seed : Γ ⊢[PRAAx] inverseNormResidue p k F R S Z c V) :
    let q := pw p k
    let A := coeffPower q F R S (coeffLift p k F R S Z) (succ p)
    Γ ⊢[PRAAx] coeffPower q F R S A (pred (pred (pw p two))) ≐ primeLift p k F R S c := by
  intro q A
  let m := pred (pw p two)
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have period := root_power_period _ _ _ _ _ _ (succ p) hq hF hR
    (coeff_lift_square_period _ _ _ _ _ _ _ _ hp hk hF hR hc seed)
  have pair : Γ ⊢[PRAAx] coeffMul q F R S A (primeLift p k F R S c) ≐ coeffUnit q F R S := by
    refine Prf.eqTrans ?_ (coeff_lift_character _ _ _ _ _ _ _ _ zero hp hk hF hR hc seed)
    exact mul_pair_congr _ _ _ _ (.eqRefl _)
      (coeff_scalar_congr _ _ _ _ _ _ pos (twist_exponent_reduce _ _ _ _ hp hk hc).eqSymm)
  exact coeff_inverse_at_predecessor _ _ _ _ _ _ _ hq hF hR
    (character_order_pos _ _ hp.andE₁ Common.one_le_two) period
    (scalar_unit_fixed _ _ _ _ _ hq hF hR) pair

theorem coeff_lift_norm_separation (p k F R S Z c V : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hc : Γ ⊢[PRAAx] neg (dvd p c)) (ne : Γ ⊢[PRAAx] neg (rem c p ≐ one))
    (seed : Γ ⊢[PRAAx] inverseNormResidue p k F R S Z c V) :
    Γ ⊢[PRAAx] separationError p k F R S
      (coeffPower (pw p k) F R S (coeffLift p k F R S Z) (succ p)) := by
  let q := pw p k
  let A := coeffPower q F R S (coeffLift p k F R S Z) (succ p)
  let m := pred (pw p two)
  have back := coeff_lift_inverse_norm p k F R S Z c V hp hk hF hR hc seed
  refine separation_error_of_power _ _ _ _ _ A (pred m) hp.andE₁ hk hF hR ?_
  ipra_rw [back] using [subst_separationError]
  have red := teichmuller_residue p k c hp
  exact scalar_separation_error _ _ _ _ _ _ hp hk hF hR
    (.impI (ne.wk.impE (red.wk.eqSymm.eqTrans .hyp0)))

theorem coeff_lift_primitive_three (k F R S Z V : PTm n)
    (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw (num 3) k) F))
    (seed : Γ ⊢[PRAAx] inverseNormResidue (num 3) k F R S Z two V) :
    Γ ⊢[PRAAx] primitiveResidue (num 3) k F R S (coeffLift (num 3) k F R S Z) (pred (pw (num 3) two)) := by
  have hp : Γ ⊢[PRAAx] prime (num 3 : PTm n) := prime_num 3 1 (by decide) (by decide) (by decide)
  have red : Γ ⊢[PRAAx] rem two (num 3 : PTm n) ≐ two :=
    Euler.rem_small hp.andE₁ (num_lt (a := 2) (b := 3) (by decide))
  have hc : Γ ⊢[PRAAx] neg (dvd (num 3 : PTm n) two) :=
    .impI ((Common.ne_of_lt (num_lt (a := 0) (b := 2) (by decide))).impE
      (red.wk.eqSymm.eqTrans .hyp0).eqSymm)
  have ne : Γ ⊢[PRAAx] neg (rem two (num 3 : PTm n) ≐ one) :=
    .impI ((Common.ne_of_lt (num_lt (a := 1) (b := 2) (by decide))).impE
      (red.wk.eqSymm.eqTrans .hyp0).eqSymm)
  have size : Γ ⊢[PRAAx] pred (pw (num 3 : PTm n) two) ≐ num 8 :=
    (congrPred (pw_numeral 3 2)).eqTrans (pred_succ (num 8))
  ipra_rw [size] using [subst_primitiveResidue]
  exact primitive_residue_order_eight _ _ _ _ _ _ hp.andE₁ hk hF hR
    ((coeff_power_congr _ _ _ _ (.eqRefl _) size.eqSymm).eqTrans
      (coeff_lift_square_period _ _ _ _ _ _ _ _ hp hk hF hR hc seed))
    (coeff_lift_norm_separation _ _ _ _ _ _ _ _ hp hk hF hR hc ne seed)

#print axioms coeff_inverse_at_predecessor
#print axioms coeff_lift_inverse_norm
#print axioms coeff_lift_norm_separation
#print axioms coeff_lift_primitive_three

end LeanProofs.IPRA.Algebra.FiniteSeries
