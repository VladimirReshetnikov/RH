import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Foundations.SequenceComposition

/-!
# Coefficient arithmetic for internally bounded series

A system supplies programs on natural-number codes and iPRA derivations
of their laws. The parameters q and F specify modulus and width.
The parameters R and S select a multiplication table and its auxiliary
data. The bounds for associativity are needed only for a valid table.

Codes need not be canonical. In particular, adding zero to an arbitrary
code may reduce it. The laws below require neutrality only on reduced
outputs. Use a local or scoped instance when choosing a representation.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra

class Coefficients where
  coeffZero {n : ℕ} (q F : PTm n) : PTm n
  coeffAdd {n : ℕ} (q F A B : PTm n) : PTm n
  coeffScale {n : ℕ} (q F a A : PTm n) : PTm n
  coeffUnit {n : ℕ} (q F R S : PTm n) : PTm n
  coeffMul {n : ℕ} (q F R S A B : PTm n) : PTm n
  coeffPower {n : ℕ} (q F R S X k : PTm n) : PTm n
  coeffSum {n : ℕ} (f : PTm 2) (q F N x : PTm n) : PTm n
  subst_coeffZero {n m : ℕ} (σ : Fin n → PTm m) (q F : PTm n) :
    Syn.subst σ (coeffZero q F) =
      coeffZero (Syn.subst σ q) (Syn.subst σ F)
  subst_coeffAdd {n m : ℕ} (σ : Fin n → PTm m) (q F A B : PTm n) :
    Syn.subst σ (coeffAdd q F A B) =
      coeffAdd (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ A) (Syn.subst σ B)
  subst_coeffScale {n m : ℕ} (σ : Fin n → PTm m) (q F a A : PTm n) :
    Syn.subst σ (coeffScale q F a A) =
      coeffScale (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ a) (Syn.subst σ A)
  subst_coeffUnit {n m : ℕ} (σ : Fin n → PTm m) (q F R S : PTm n) :
    Syn.subst σ (coeffUnit q F R S) =
      coeffUnit (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ R) (Syn.subst σ S)
  subst_coeffMul {n m : ℕ} (σ : Fin n → PTm m) (q F R S A B : PTm n) :
    Syn.subst σ (coeffMul q F R S A B) =
      coeffMul (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ R) (Syn.subst σ S) (Syn.subst σ A) (Syn.subst σ B)
  subst_coeffPower {n m : ℕ} (σ : Fin n → PTm m) (q F R S X k : PTm n) :
    Syn.subst σ (coeffPower q F R S X k) =
      coeffPower (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ R) (Syn.subst σ S) (Syn.subst σ X) (Syn.subst σ k)
  subst_coeffSum {n m : ℕ} (σ : Fin n → PTm m) (f : PTm 2) (q F N x : PTm n) :
    Syn.subst σ (coeffSum f q F N x) =
      coeffSum f (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ N) (Syn.subst σ x)
  add_assoc_vec {n : ℕ} {Γ : List (Fm PTm n)} (q F A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffAdd q F A B) C ≐ coeffAdd q F A (coeffAdd q F B C)
  add_comm_vec {n : ℕ} {Γ : List (Fm PTm n)} (q F A B : PTm n) :
    Γ ⊢[PRAAx] coeffAdd q F A B ≐ coeffAdd q F B A
  zero_scalar {n : ℕ} {Γ : List (Fm PTm n)} (q F c A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffZero q F) (coeffScale q F c A) ≐
      coeffScale q F c A
  mul_add_vec {n : ℕ} {Γ : List (Fm PTm n)} (q F R S A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffMul q F R S A (coeffAdd q F B C) ≐
      coeffAdd q F (coeffMul q F R S A B) (coeffMul q F R S A C)
  add_mul_vec {n : ℕ} {Γ : List (Fm PTm n)} (q F R S A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffAdd q F A B) C ≐
      coeffAdd q F (coeffMul q F R S A C) (coeffMul q F R S B C)
  scalar_add_vec {n : ℕ} {Γ : List (Fm PTm n)} (q F a b A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F (a+b) A ≐
      coeffAdd q F (coeffScale q F a A) (coeffScale q F b A)
  empty_product {n : ℕ} {Γ : List (Fm PTm n)} (q F R S A : PTm n) :
    Γ ⊢[PRAAx] coeffMul q F R S A (coeffZero q F) ≐ coeffZero q F
  zero_add_product {n : ℕ} {Γ : List (Fm PTm n)} (q F R S A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffZero q F) (coeffMul q F R S A B) ≐
      coeffMul q F R S A B
  empty_left_product {n : ℕ} {Γ : List (Fm PTm n)} (q F R S A : PTm n) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffZero q F) A ≐ coeffZero q F
  empty_add_empty {n : ℕ} {Γ : List (Fm PTm n)} (q F : PTm n) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffZero q F) (coeffZero q F) ≐ coeffZero q F
  scalar_zero_vec {n : ℕ} {Γ : List (Fm PTm n)} (q F a : PTm n) :
    Γ ⊢[PRAAx] coeffScale q F a (coeffZero q F) ≐ coeffZero q F
  scalar_sum_vec {n : ℕ} {Γ : List (Fm PTm n)} (q F a A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F a (coeffAdd q F A B) ≐
      coeffAdd q F (coeffScale q F a A) (coeffScale q F a B)
  one_product {n : ℕ} {Γ : List (Fm PTm n)} (q F R S A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffMul q F R S A B) ≐ coeffMul q F R S A B
  coeff_sum_zero {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2) (q F x : PTm n) :
    Γ ⊢[PRAAx] coeffSum f q F zero x ≐ coeffZero q F
  coeff_sum_succ {n : ℕ} {Γ : List (Fm PTm n)} (f : PTm 2) (q F N x : PTm n) :
    Γ ⊢[PRAAx] coeffSum f q F (succ N) x ≐ coeffAdd q F (coeffSum f q F N x) (inst2 f N x)
  coeff_mul_comm {n : ℕ} {Γ : List (Fm PTm n)} (q F R S A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffMul q F R S A B ≐ coeffMul q F R S B A
  coeff_mul_assoc {n : ℕ} {Γ : List (Fm PTm n)} (q F R S A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] mul (mul A B) C ≐ mul A (mul B C)
  unit_square {n : ℕ} {Γ : List (Fm PTm n)} (q F R S : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let u := coeffUnit q F R S
    Γ ⊢[PRAAx] coeffMul q F R S u u ≐ u
  coeff_power_zero {n : ℕ} {Γ : List (Fm PTm n)} (q F R S X : PTm n) :
    Γ ⊢[PRAAx] coeffPower q F R S X zero ≐ coeffUnit q F R S
  coeff_power_succ {n : ℕ} {Γ : List (Fm PTm n)} (q F R S X k : PTm n) :
    Γ ⊢[PRAAx] coeffPower q F R S X (succ k) ≐ coeffMul q F R S (coeffPower q F R S X k) X
  coeff_scalar_left {n : ℕ} {Γ : List (Fm PTm n)} (q F R S c A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffScale q F c A) B ≐ coeffScale q F c (coeffMul q F R S A B)
  coeff_scalar_right {n : ℕ} {Γ : List (Fm PTm n)} (q F R S c A B : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffMul q F R S A (coeffScale q F c B) ≐ coeffScale q F c (coeffMul q F R S A B)
  scale_mul {n : ℕ} {Γ : List (Fm PTm n)} (q F a b A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F a (coeffScale q F b A) ≐ coeffScale q F (a*b) A

open Coefficients

attribute [simp] subst_coeffZero subst_coeffUnit subst_coeffAdd subst_coeffMul
  subst_coeffPower subst_coeffScale subst_coeffSum

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem mul_pair_congr (q F R S : PTm n) {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] coeffMul q F R S a b ≐ coeffMul q F R S a' b' := by
  ipra_rw [ha,hb] using [subst_coeffMul]

theorem sum_congr (q F : PTm n) {a a' b b' : PTm n}
    (ha : Γ ⊢[PRAAx] a ≐ a') (hb : Γ ⊢[PRAAx] b ≐ b') :
    Γ ⊢[PRAAx] coeffAdd q F a b ≐ coeffAdd q F a' b' := by
  ipra_rw [ha,hb] using [subst_coeffAdd]

theorem scalar_right_congr (q F a : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] coeffScale q F a A ≐ coeffScale q F a B := by
  ipra_rw [h] using [subst_coeffScale]

#print axioms mul_pair_congr
#print axioms sum_congr
#print axioms scalar_right_congr

end LeanProofs.IPRA.Algebra.FiniteSeries
