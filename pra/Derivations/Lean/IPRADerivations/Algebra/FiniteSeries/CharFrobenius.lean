import IPRADerivations.Algebra.FiniteSeries.CoefficientFrobenius
import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.Frobenius
import IPRADerivations.Core.EuclidLemma

/-! # Frobenius is a ring map in characteristic p

In a coefficient packet of prime modulus `p`, raising to the power `p^e` is
additive (`frobenius_add`): the error of `coeff_frobenius_with_error` is a
multiple of `p` and vanishes. Powers of products are products of powers in
every packet (`power_of_product`). Together `A ↦ A^(p^e)` is a ring
endomorphism of the packet: this is the map that sends the residue field into a
truncated residue ring in the tower construction. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

/-- `(ab)(cd) = (ac)(bd)`. -/
theorem mul_four (q F R S a b c d : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffMul q F R S a b) (coeffMul q F R S c d) ≐
      coeffMul q F R S (coeffMul q F R S a c) (coeffMul q F R S b d) := by
  have pos := le_trans Common.one_le_two hq
  have assoc := coeff_mul_assoc (Γ := Γ) q F R S
  refine (assoc a b _ hq hF hR).eqTrans ?_
  refine (mul_pair_congr _ _ _ _ (.eqRefl a) ((assoc b c d hq hF hR).eqSymm.eqTrans
    ((mul_pair_congr _ _ _ _ (coeff_mul_comm _ _ _ _ b c pos hF) (.eqRefl d)).eqTrans (assoc c b d hq hF hR)))).eqTrans ?_
  exact (assoc a c _ hq hF hR).eqSymm

/-- Powers of a product are products of powers. -/
theorem power_of_product (q F R S A B m : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffMul q F R S A B) m ≐
      coeffMul q F R S (coeffPower q F R S A m) (coeffPower q F R S B m) := by
  have base : Γ ⊢[PRAAx] coeffPower q F R S (coeffMul q F R S A B) zero ≐
      coeffMul q F R S (coeffPower q F R S A zero) (coeffPower q F R S B zero) :=
    (coeff_power_zero _ _ _ _ _).eqTrans ((unit_square q F R S hq hF hR).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ (coeff_power_zero _ _ _ _ _).eqSymm (coeff_power_zero _ _ _ _ _).eqSymm))
  ipra_induct m using [subst_coeffPower,subst_coeffMul]
  · exact base
  · ipra_step [ih] with [base,hq,hF,hR] using [subst_coeffPower,subst_coeffMul]
    refine (coeff_power_succ _ _ _ _ _ _).eqTrans ((mul_pair_congr _ _ _ _ ih (.eqRefl _)).eqTrans ?_)
    refine (mul_four _ _ _ _ _ _ _ _ hq hF hR).eqTrans ?_
    exact mul_pair_congr _ _ _ _ (coeff_power_succ _ _ _ _ _ _).eqSymm (coeff_power_succ _ _ _ _ _ _).eqSymm

theorem power_exponent_congr (q F R S A : PTm n) {m m' : PTm n} (h : Γ ⊢[PRAAx] m ≐ m') :
    Γ ⊢[PRAAx] coeffPower q F R S A m ≐ coeffPower q F R S A m' := by
  ipra_rw [h] using [subst_coeffPower]

/-- `A^m` with `m ≥ 1` is unchanged by adding zero. -/
theorem power_add_zero (q F R S A m : PTm n) (hq : Γ ⊢[PRAAx] le one q) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffPower q F R S A m) (coeffZero q F) ≐ coeffPower q F R S A m := by
  have e : Γ ⊢[PRAAx] coeffPower q F R S A m ≐ coeffMul q F R S (coeffPower q F R S A (pred m)) A := by
    exact (power_exponent_congr q F R S A (Common.pos_of_one_le hm)).eqTrans (coeff_power_succ q F R S A (pred m))
  refine (add_comm_vec _ _ _ _).eqTrans ((sum_congr _ _ (.eqRefl _) e).eqTrans ?_)
  exact (zero_add_product _ _ _ _ _ _ hq).eqTrans e.eqSymm

variable [ModularCoefficients]

/-- In characteristic `p` the power `p^e` is additive. -/
theorem frobenius_add (p F R S A B e : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffPower p F R S (coeffAdd p F A B) (pw p e) ≐
      coeffAdd p F (coeffPower p F R S A (pw p e)) (coeffPower p F R S B (pw p e)) := by
  have h2 := hp.andE₁
  have pos := le_trans Common.one_le_two h2
  have ep : Γ ⊢[PRAAx] succ (pred p) ≐ p := (Common.pos_of_one_le pos).eqSymm
  have dvp : Γ ⊢[PRAAx] dvd p p := dvd_congr_left ep (dvd_congr ep (dvd_self (pred p)))
  have hm : Γ ⊢[PRAAx] le one (pw p e) := pw_one_le pos e
  refine (coeff_frobenius_with_error p F R S A B p e h2 hF hR hp).eqTrans ?_
  refine sum_congr _ _ ?_ (.eqRefl _)
  exact (sum_congr _ _ (.eqRefl _) (ModularCoefficients.coeff_scale_dvd p F p _ pos dvp)).eqTrans
    (power_add_zero p F R S A _ pos hm)

#print axioms power_of_product
#print axioms frobenius_add

end LeanProofs.IPRA.Algebra.FiniteSeries
