import IPRADerivations.Algebra.FiniteFields.Words.Power
import IPRADerivations.Algebra.FiniteFields.Words.Additive
import IPRADerivations.Algebra.PolynomialWords.MonicPrefix

/-! # Ring laws at the working width of the polynomial basis

Reduced words multiply over any coefficient modulus at least two.
The modulus may be composite and the monic relation may factor. -/

set_option autoImplicit false
set_option maxHeartbeats 840000

namespace LeanProofs.IPRA.Algebra.FiniteFields

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open HeckeColengthMonicWordMultiplication (reduced_word_product_lt reduced_word_product_assoc)
open WordField
open LeanProofs.IPRA.Algebra.PolynomialWords (reduced_word_product_add_right)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q d J a b c i : PTm n}

theorem monic_mul_lt (A B : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hJ : Γ ⊢[PRAAx] lt J (pw q d)) :
    Γ ⊢[PRAAx] lt (mul q d J A B) (pw q d) :=
  reduced_word_product_lt _ _ _ _ _ _ hq hJ (fits d)

theorem monic_power_lt (Z u : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hd : Γ ⊢[PRAAx] le one d) (hJ : Γ ⊢[PRAAx] lt J (pw q d)) :
    Γ ⊢[PRAAx] lt (power q d J Z u) (pw q d) := by
  ipra_cases (zero_or_succ u) as [zeroExp,nextExp] with [hq,hd,hJ]
  · ipra_rw [zeroExp,initial] using [subst_power]
    exact lt_of_lt_of_le hq (le_base_pw hd)
  · ipra_rw [nextExp,advance] using [subst_power]
    exact monic_mul_lt _ _ hq hJ

theorem monic_mul_comm (d J : PTm n) (hq : Γ ⊢[PRAAx] le one q) (a b : PTm n) :
    Γ ⊢[PRAAx] mul q d J a b ≐ mul q d J b a :=
  rmod_congr_arg (pmul_comm _ _ _ _ hq)

theorem monic_mul_assoc (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] lt J (pw q d))
    (ha : Γ ⊢[PRAAx] lt a (pw q d)) (hb : Γ ⊢[PRAAx] lt b (pw q d))
    (hc : Γ ⊢[PRAAx] lt c (pw q d)) :
    Γ ⊢[PRAAx] mul q d J (mul q d J a b) c ≐ mul q d J a (mul q d J b c) :=
  reduced_word_product_assoc _ _ _ _ _ _ _ hq hJ (wide d) ha hb hc

theorem monic_distribute (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] lt J (pw q d))
    (a b c : PTm n) :
    Γ ⊢[PRAAx] mul q d J a (plus q d b c) ≐ plus q d (mul q d J a b) (mul q d J a c) :=
  reduced_word_product_add_right _ _ _ _ _ _ _ hq hJ (fits d)

theorem monic_left_one (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] lt J (pw q d))
    (ha : Γ ⊢[PRAAx] lt a (pw q d)) : Γ ⊢[PRAAx] mul q d J one a ≐ a := by
  have fit := lt_of_lt_of_le ha (pw_le_pw_exp (le_trans Common.one_le_two hq) (fits d))
  exact (rmod_congr_arg (pmul_one_left q _ a hq fit)).eqTrans (rmod_low hq hJ (fits d) ha)

theorem monic_right_zero (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] lt J (pw q d))
    (a : PTm n) : Γ ⊢[PRAAx] mul q d J a zero ≐ zero := by
  have l := le_trans Common.one_le_two hq
  exact (monic_mul_comm d J l _ _).eqTrans ((rmod_congr_arg (pmul_zero_left q _ a l)).eqTrans
    (rmod_low hq hJ (fits d) (zero_lt_pw l d)))

theorem monic_scalar_digit (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] lt J (pw q d))
    (ha : Γ ⊢[PRAAx] lt a q) (hb : Γ ⊢[PRAAx] lt b (pw q d)) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] coef q (mul q d J a b) i ≐ rem (a * coef q b i) q := by
  have l := le_trans Common.one_le_two hq
  have e : Γ ⊢[PRAAx] mul q d J a b ≐ psmul q (width d) a b :=
    (rmod_congr_arg (pmul_const l ha)).eqTrans
      (rmod_low hq hJ (fits d) (psmul_low l hb (fits d)))
  exact (coef_congr (.eqRefl _) e (.eqRefl _)).eqTrans
    (psmul_coef _ _ _ _ l (lt_of_lt_of_le hi (fits d)))

#print axioms monic_mul_lt
#print axioms monic_power_lt
#print axioms monic_mul_comm
#print axioms monic_mul_assoc
#print axioms monic_distribute
#print axioms monic_left_one
#print axioms monic_right_zero
#print axioms monic_scalar_digit

end LeanProofs.IPRA.Algebra.FiniteFields
