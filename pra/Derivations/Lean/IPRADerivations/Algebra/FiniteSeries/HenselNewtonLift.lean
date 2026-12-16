import IPRADerivations.Algebra.FiniteSeries.PackedEvaluation
import IPRADerivations.Algebra.FiniteSeries.CoefficientSubtraction
import IPRADerivations.Algebra.FiniteSeries.ParameterNilpotence
import IPRADerivations.Algebra.FiniteSeries.GeometricInverse

/-! # Constructive Hensel/Newton lifting and uniqueness in finite series

General algebraic Hensel/Newton lifting over any modular unital coefficient algebra `[Coefficients]`,
`[ModularCoefficients]`, `[UnitalCoefficients]` (with zero `GRH` dependencies and no monic quotient
imports):

- **Section 0**: `UnitalCoefficients` typeclass and modular coefficient ring helpers (`coeffNeg`,
  `coeffSub`, cancellation, distribution, `coeff_mul_assoc_swap12`, and `le k (pw two k)`).
- **Section 1**: Formal derivative `packedDeriv` and exact first/second-order Taylor expansions for
  powers and packed polynomial evaluations (`coeff_power_add_first`, `coeff_power_taylor`,
  `packed_eval_add_first`, `packed_eval_taylor`, `packed_deriv_add_first`).
- **Section 2**: Division-free joint Newton-Schulz iteration (`newtonRoot`, `newtonInv`) and exact
  quadratic residual/inverse-defect step (`newton_step_quadratic`).
- **Section 3**: Iterated quadratic convergence (`hensel_newton_invariant`), exact root lifting modulo
  any nilpotent ideal `(z)` (`hensel_exact_root`), and uniqueness of the lifted root
  (`hensel_root_unique_at`, `hensel_root_unique`).
- **Section 4**: Monic evaluation power reduction (`packed_eval_monic_power_eq`) and specialized
  `p`-adic (`padic_hensel_exact_root`, `padic_hensel_root_unique`) and uniformizer/parameter
  (`parameter_hensel_exact_root`, `parameter_hensel_root_unique`) Hensel lifts.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')

/-- Coefficient algebra whose unit acts by coordinate reduction (`1 • A`). -/
class UnitalCoefficients [Coefficients] where
  unit_action {n : ℕ} {Γ : List (Fm PTm n)} (q F R S A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ coeffScale q F one A

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem le_pw_two (k : PTm n) : Γ ⊢[PRAAx] le k (pw two k) := by
  ipra_induct k using [pw]
  · exact zero_monus _
  · ipra_step [ih] using [pw]
    let m : PTm (n + 1) := var 0
    let Δ := le m (pw two m) :: List.map Fm.shift Γ
    have hpow : Δ ⊢[PRAAx] le one (pw two m) := pw_one_le Common.one_le_two m
    have hsum : Δ ⊢[PRAAx] le (m + one) (pw two m + pw two m) := add_le_add₂ ih hpow
    have hstep : Δ ⊢[PRAAx] pw two m + pw two m ≐ pw two (succ m) :=
      (by ipra_ring : Δ ⊢[PRAAx] pw two m + pw two m ≐ pw two m * two).eqTrans (pw_succ two m).eqSymm
    exact le_congr (succ_eq_add_one m).eqSymm hstep hsum

theorem one_le_pw_two (k : PTm n) : Γ ⊢[PRAAx] le one (pw two k) :=
  pw_one_le Common.one_le_two k

/-! ## Section 0: Modular Coefficient Ring Helpers -/

section Helpers

variable [Coefficients]

/-- Additive inverse in a modular coefficient algebra: `-A := (q - 1) • A`. -/
def coeffNeg (q F A : PTm n) : PTm n := coeffScale q F (pred q) A
omit [Coefficients] in
ipra_subst coeffNeg [subst_coeffScale]

/-- Difference in a modular coefficient algebra: `A - B := A + (-B)`. -/
def coeffSub (q F A B : PTm n) : PTm n := coeffAdd q F A (coeffNeg q F B)
omit [Coefficients] in
ipra_subst coeffSub [subst_coeffAdd, subst_coeffNeg]

theorem coeffNeg_congr (q F : PTm n) {A B : PTm n} (h : Γ ⊢[PRAAx] A ≐ B) :
    Γ ⊢[PRAAx] coeffNeg q F A ≐ coeffNeg q F B :=
  scalar_right_congr q F (pred q) h

theorem coeffSub_congr (q F : PTm n) {A A' B B' : PTm n}
    (hA : Γ ⊢[PRAAx] A ≐ A') (hB : Γ ⊢[PRAAx] B ≐ B') :
    Γ ⊢[PRAAx] coeffSub q F A B ≐ coeffSub q F A' B' :=
  sum_congr q F hA (coeffNeg_congr q F hB)

theorem coeff_scale_congr_scalar (q F : PTm n) {a b : PTm n} (A : PTm n)
    (h : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] coeffScale q F a A ≐ coeffScale q F b A := by
  ipra_rw [h] using [subst_coeffScale]

theorem coeff_scale_one_scale (q F c A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffScale q F c A) ≐ coeffScale q F c A := by
  refine (scale_mul q F one c A hq).eqTrans ?_
  ipra_rw [one_mul c] using [subst_coeffScale]

theorem coeff_scale_one_add (q F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A)
    (hB : Γ ⊢[PRAAx] coeffScale q F one B ≐ B) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffAdd q F A B) ≐ coeffAdd q F A B :=
  (scalar_sum_vec q F one A B hq).eqTrans (sum_congr q F hA hB)

theorem coeff_zero_add_of_red (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffZero q F) A ≐ A :=
  (sum_congr q F (.eqRefl _) hA.eqSymm).eqTrans ((zero_scalar q F one A hq).eqTrans hA)

theorem coeff_add_zero_of_red (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    Γ ⊢[PRAAx] coeffAdd q F A (coeffZero q F) ≐ A :=
  (add_comm_vec q F A (coeffZero q F)).eqTrans (coeff_zero_add_of_red q F A hq hA)

theorem coeff_unit_mul_of_red [UnitalCoefficients] (q F R S A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) A ≐ A :=
  (UnitalCoefficients.unit_action q F R S A hq hF hR).eqTrans hA

theorem coeff_mul_unit_of_red [UnitalCoefficients] (q F R S A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    Γ ⊢[PRAAx] coeffMul q F R S A (coeffUnit q F R S) ≐ A :=
  (coeff_mul_comm q F R S A (coeffUnit q F R S) (le_trans Common.one_le_two hq) hF).eqTrans
    (coeff_unit_mul_of_red q F R S A hq hF hR hA)

theorem coeff_neg_red (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffNeg q F A) ≐ coeffNeg q F A :=
  coeff_scale_one_scale q F (pred q) A hq

theorem coeff_sub_red (q F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffSub q F A B) ≐ coeffSub q F A B :=
  coeff_scale_one_add q F A (coeffNeg q F B) hq hA (coeff_neg_red q F B hq)

theorem coeff_mul_neg_left (q F R S A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffNeg q F A) B ≐ coeffNeg q F (coeffMul q F R S A B) :=
  coeff_scalar_left q F R S (pred q) A B hq

theorem coeff_mul_neg_right (q F R S A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffMul q F R S A (coeffNeg q F B) ≐ coeffNeg q F (coeffMul q F R S A B) :=
  coeff_scalar_right q F R S (pred q) A B hq hF

theorem coeff_neg_add (q F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffNeg q F (coeffAdd q F A B) ≐ coeffAdd q F (coeffNeg q F A) (coeffNeg q F B) :=
  scalar_sum_vec q F (pred q) A B hq

theorem coeff_mul_sub_left (q F R S A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffSub q F A B) C ≐
      coeffSub q F (coeffMul q F R S A C) (coeffMul q F R S B C) :=
  (add_mul_vec q F R S A (coeffNeg q F B) C hq).eqTrans
    (sum_congr q F (.eqRefl _) (coeff_mul_neg_left q F R S B C hq))

theorem coeff_mul_sub_right (q F R S A B C : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] coeffMul q F R S A (coeffSub q F B C) ≐
      coeffSub q F (coeffMul q F R S A B) (coeffMul q F R S A C) :=
  (mul_add_vec q F R S A B (coeffNeg q F C) hq).eqTrans
    (sum_congr q F (.eqRefl _) (coeff_mul_neg_right q F R S A C hq hF))

theorem coeff_scale_two_of_red (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    Γ ⊢[PRAAx] coeffScale q F two A ≐ coeffAdd q F A A := by
  have h2 : Γ ⊢[PRAAx] two ≐ one + one := by ipra_ring
  refine Prf.eqTrans ?_ ((scalar_add_vec q F one one A hq).eqTrans (sum_congr q F hA hA))
  ipra_rw [h2] using [subst_coeffScale]

theorem coeff_power_one_of_red [UnitalCoefficients] (q F R S A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    Γ ⊢[PRAAx] coeffPower q F R S A one ≐ A :=
  (coeff_power_succ q F R S A zero).eqTrans
    ((mul_pair_congr q F R S (coeff_power_zero q F R S A) (.eqRefl _)).eqTrans
      (coeff_unit_mul_of_red q F R S A hq hF hR hA))

theorem coeff_power_two_eq_mul [UnitalCoefficients] (q F R S A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    Γ ⊢[PRAAx] coeffPower q F R S A two ≐ coeffMul q F R S A A :=
  (coeff_power_succ q F R S A one).eqTrans
    (mul_pair_congr q F R S (coeff_power_one_of_red q F R S A hq hF hR hA) (.eqRefl _))

theorem coeff_power_zero_of_le (q F R S z K m : PTm n) (hq : Γ ⊢[PRAAx] le two q)
    (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hKm : Γ ⊢[PRAAx] le K m) :
    Γ ⊢[PRAAx] coeffPower q F R S z m ≐ coeffZero q F :=
  (coeff_power_congr q F R S (.eqRefl _) (eq_add_of_le hKm)).eqTrans
    ((coeff_power_add q F R S z K (monus m K) hq hF hR).eqTrans
      ((mul_pair_congr q F R S hK (.eqRefl _)).eqTrans (empty_left_product q F R S _)))

theorem coeff_mul_assoc_swap12 (q F R S A B C : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S A (coeffMul q F R S B C) ≐
      coeffMul q F R S B (coeffMul q F R S A C) :=
  (coeff_mul_assoc q F R S A B C hq hF hR).eqSymm.eqTrans
    ((mul_pair_congr q F R S (coeff_mul_comm q F R S A B (le_trans Common.one_le_two hq) hF)
      (.eqRefl C)).eqTrans (coeff_mul_assoc q F R S B A C hq hF hR))

theorem coeff_mul_pair_swap (q F R S A B C D : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffMul q F R S A B) (coeffMul q F R S C D) ≐
      coeffMul q F R S (coeffMul q F R S A C) (coeffMul q F R S B D) := by
  refine (coeff_mul_assoc q F R S A B (coeffMul q F R S C D) hq hF hR).eqTrans
    (Prf.eqTrans ?_ (coeff_mul_assoc q F R S A C (coeffMul q F R S B D) hq hF hR).eqSymm)
  refine mul_pair_congr q F R S (.eqRefl _) ?_
  refine (coeff_mul_assoc q F R S B C D hq hF hR).eqSymm.eqTrans
    (Prf.eqTrans ?_ (coeff_mul_assoc q F R S C B D hq hF hR))
  exact mul_pair_congr q F R S (coeff_mul_comm q F R S B C (le_trans Common.one_le_two hq) hF) (.eqRefl _)

variable [ModularCoefficients]

theorem coeff_scale_zero (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F zero A ≐ coeffZero q F :=
  ModularCoefficients.coeff_scale_dvd q F zero A hq
    (dvd_of_eq' (Common.pos_of_one_le hq) (mul_zero q).eqSymm)

theorem coeff_add_neg_of_red (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    Γ ⊢[PRAAx] coeffAdd q F A (coeffNeg q F A) ≐ coeffZero q F :=
  coeff_add_inverse q F A hq hA

theorem coeff_sub_self_of_red (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    Γ ⊢[PRAAx] coeffSub q F A A ≐ coeffZero q F :=
  coeff_add_inverse q F A hq hA

theorem coeff_neg_neg_of_red (q F A : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A) :
    Γ ⊢[PRAAx] coeffNeg q F (coeffNeg q F A) ≐ A := by
  have n1 : Γ ⊢[PRAAx] coeffAdd q F (coeffNeg q F A) (coeffNeg q F (coeffNeg q F A)) ≐ coeffZero q F :=
    coeff_add_inverse q F (coeffNeg q F A) hq (coeff_neg_red q F A hq)
  have n2 : Γ ⊢[PRAAx] coeffAdd q F A (coeffNeg q F A) ≐ coeffZero q F :=
    coeff_add_inverse q F A hq hA
  have eqc : Γ ⊢[PRAAx] coeffAdd q F (coeffNeg q F (coeffNeg q F A)) (coeffNeg q F A) ≐
      coeffAdd q F A (coeffNeg q F A) :=
    (add_comm_vec q F _ (coeffNeg q F A)).eqTrans (n1.eqTrans n2.eqSymm)
  have canc := coeff_cancel_right q F (coeffNeg q F (coeffNeg q F A)) A (coeffNeg q F A) hq
    (coeff_neg_red q F A hq) eqc
  exact (coeff_add_zero_of_red q F _ hq (coeff_neg_red q F (coeffNeg q F A) hq)).eqSymm.eqTrans
    (canc.eqTrans (coeff_add_zero_of_red q F A hq hA))

theorem coeff_sub_add_cancel_of_red (q F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A)
    (hB : Γ ⊢[PRAAx] coeffScale q F one B ≐ B) :
    Γ ⊢[PRAAx] coeffAdd q F (coeffSub q F A B) B ≐ A := by
  refine (add_assoc_vec q F A (coeffNeg q F B) B hq).eqTrans ?_
  refine (sum_congr q F (.eqRefl _) ((add_comm_vec q F (coeffNeg q F B) B).eqTrans
    (coeff_add_inverse q F B hq hB))).eqTrans ?_
  exact coeff_add_zero_of_red q F A hq hA

theorem coeff_add_sub_cancel_of_red (q F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A)
    (hB : Γ ⊢[PRAAx] coeffScale q F one B ≐ B) :
    Γ ⊢[PRAAx] coeffSub q F (coeffAdd q F A B) B ≐ A := by
  refine (add_assoc_vec q F A B (coeffNeg q F B) hq).eqTrans ?_
  exact (sum_congr q F (.eqRefl _) (coeff_add_inverse q F B hq hB)).eqTrans
    (coeff_add_zero_of_red q F A hq hA)

theorem coeff_eq_of_sub_zero_of_red (q F A B : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hA : Γ ⊢[PRAAx] coeffScale q F one A ≐ A)
    (hB : Γ ⊢[PRAAx] coeffScale q F one B ≐ B)
    (h : Γ ⊢[PRAAx] coeffSub q F A B ≐ coeffZero q F) :
    Γ ⊢[PRAAx] A ≐ B :=
  (coeff_sub_add_cancel_of_red q F A B hq hA hB).eqSymm.eqTrans
    ((sum_congr q F h (.eqRefl _)).eqTrans (coeff_zero_add_of_red q F B hq hB))

end Helpers

/-! ## Section 1: Formal Derivative and Exact Taylor Identities -/

section Taylor

variable [Coefficients]

/-- Body for formal derivative `Σ_{i<M} i · A_i · X^{i-1}` aligned on `i < M`. -/
def packedDerivTerm : PTm 2 :=
  let qJ := fstT (fstT (var 1))
  let rs := sndT (fstT (var 1))
  let XA := fstT (sndT (var 1))
  coeffScale (fstT qJ) (sndT qJ) (var 0 * entry (sndT XA) (var 0))
    (coeffPower (fstT qJ) (sndT qJ) (fstT rs) (sndT rs) (fstT XA) (pred (var 0)))

/-- Formal derivative of a degree `< M` packed polynomial evaluated at `X`. -/
def packedDeriv (q J r s X M A : PTm n) :=
  coeffSum packedDerivTerm q J M (crossData q J r s X A zero)
omit [Coefficients] in
ipra_subst packedDeriv [subst_coeffSum, subst_crossData]

theorem packed_deriv_term (q J r s X A i : PTm n) :
    Γ ⊢[PRAAx] inst2 packedDerivTerm i (crossData q J r s X A zero) ≐
      coeffScale q J (i * entry A i) (coeffPower q J r s X (pred i)) := by
  ipra_eval [packedDerivTerm, crossData, subst_coeffScale, subst_entry, subst_coeffPower]

theorem packed_deriv_zero (q J r s X A : PTm n) :
    Γ ⊢[PRAAx] packedDeriv q J r s X zero A ≐ coeffZero q J :=
  coeff_sum_zero packedDerivTerm q J (crossData q J r s X A zero)

theorem packed_deriv_succ (q J r s X M A : PTm n) :
    Γ ⊢[PRAAx] packedDeriv q J r s X (succ M) A ≐
      coeffAdd q J (packedDeriv q J r s X M A)
        (coeffScale q J (M * entry A M) (coeffPower q J r s X (pred M))) :=
  (coeff_sum_succ packedDerivTerm q J M (crossData q J r s X A zero)).eqTrans
    (sum_congr q J (.eqRefl _) (packed_deriv_term q J r s X A M))

theorem packed_deriv_congr (q J r s : PTm n) {X X' M M' A A' : PTm n}
    (hX : Γ ⊢[PRAAx] X ≐ X') (hM : Γ ⊢[PRAAx] M ≐ M') (hA : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] packedDeriv q J r s X M A ≐ packedDeriv q J r s X' M' A' := by
  ipra_rw [hX, hM, hA] using [subst_packedDeriv]

theorem packed_eval_congr (q J r s : PTm n) {X X' M M' A A' : PTm n}
    (hX : Γ ⊢[PRAAx] X ≐ X') (hM : Γ ⊢[PRAAx] M ≐ M') (hA : Γ ⊢[PRAAx] A ≐ A') :
    Γ ⊢[PRAAx] packedEval q J r s X M A ≐ packedEval q J r s X' M' A' := by
  ipra_rw [hX, hM, hA] using [subst_packedEval]

theorem packed_eval_reduced (q J r s X M A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q J one (packedEval q J r s X M A) ≐ packedEval q J r s X M A :=
  monic_eval_reduced q J r s X M A hq

theorem packed_deriv_reduced (q J r s X M A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q J one (packedDeriv q J r s X M A) ≐ packedDeriv q J r s X M A := by
  refine fold_scale packedDerivTerm packedDerivTerm q J one M _ _ hq ?_
  ipra_enter [_hi] with [hq] using [subst_crossData]
  exact (scalar_right_congr _ _ _ (packed_deriv_term _ _ _ _ _ _ _)).eqTrans
    ((coeff_scale_one_scale _ _ _ _ hq).eqTrans (packed_deriv_term _ _ _ _ _ _ _).eqSymm)

/-- Packed parameters `(q, F, R, S, w, h)` for shifted power quotients. -/
def pqData (q F R S w h : PTm n) := pairT (pairT (pairT q F) (pairT R S)) (pairT w h)
omit [Coefficients] in
ipra_subst pqData

private def pfStart : PTm 1 :=
  let qF := fstT (fstT (var 0))
  coeffZero (fstT qF) (sndT qF)

private def pfStep : PTm 3 :=
  let qF := fstT (fstT (var 2))
  let rs := sndT (fstT (var 2))
  let wh := sndT (var 2)
  let q := fstT qF
  let F := sndT qF
  coeffAdd q F (coeffPower q F (fstT rs) (sndT rs) (fstT wh) (var 0))
    (coeffMul q F (fstT rs) (sndT rs) (var 1) (coeffAdd q F (fstT wh) (sndT wh)))

/-- First-order difference quotient `Q₁(i)` satisfying `(w + h)^i = w^i + h · Q₁(i)`. -/
def powerFirstQuot (q F R S w h i : PTm n) := ap2 (rec2 pfStart pfStep) i (pqData q F R S w h)
omit [Coefficients] in
ipra_subst powerFirstQuot [subst_ap2, subst_pqData]

theorem powerFirstQuot_zero (q F R S w h : PTm n) :
    Γ ⊢[PRAAx] powerFirstQuot q F R S w h zero ≐ coeffZero q F := by
  refine (rec2_zero pfStart pfStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 pfStart (pqData q F R S w h) ≐ _
  ipra_eval [inst1, pfStart, pqData, subst_coeffZero]

theorem powerFirstQuot_succ (q F R S w h i : PTm n) :
    Γ ⊢[PRAAx] powerFirstQuot q F R S w h (succ i) ≐
      coeffAdd q F (coeffPower q F R S w i)
        (coeffMul q F R S (powerFirstQuot q F R S w h i) (coeffAdd q F w h)) := by
  refine (rec2_succ pfStart pfStep i _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 pfStep i (powerFirstQuot q F R S w h i) (pqData q F R S w h) ≐ _
  ipra_eval [pfStep, pqData, subst_coeffAdd, subst_coeffMul, subst_coeffPower]

theorem powerFirstQuot_red (q F R S w h i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffScale q F one (powerFirstQuot q F R S w h i) ≐
      powerFirstQuot q F R S w h i := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct i using [subst_coeffScale, subst_powerFirstQuot]
  · ipra_rw [powerFirstQuot_zero] using [subst_coeffScale]
    exact scalar_zero_vec q F one
  · ipra_step [ih] with [hq, hF, hR, pos] using [subst_coeffScale, subst_powerFirstQuot, pw]
    ipra_rw [powerFirstQuot_succ] using [subst_coeffScale]
    exact coeff_scale_one_add _ _ _ _ pos (one_fixes_power _ _ _ _ _ _ hq hF hR) (one_product _ _ _ _ _ _ pos)

theorem coeff_power_add_first (q F R S w h i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffAdd q F w h) i ≐
      coeffAdd q F (coeffPower q F R S w i) (coeffMul q F R S h (powerFirstQuot q F R S w h i)) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct i using [subst_coeffPower, subst_coeffAdd, subst_coeffMul, subst_powerFirstQuot]
  · exact (coeff_power_zero q F R S (coeffAdd q F w h)).eqTrans
      ((coeff_add_zero_of_red q F (coeffUnit q F R S) pos (coeff_unit_one q F R S hq hF hR)).eqSymm.eqTrans
        (sum_congr q F (coeff_power_zero q F R S w).eqSymm
          ((empty_product q F R S h).eqSymm.eqTrans
            (mul_pair_congr q F R S (.eqRefl h) (powerFirstQuot_zero q F R S w h).eqSymm))))
  · ipra_step [ih] with [hq, hF, hR, pos] using
      [subst_coeffPower, subst_coeffAdd, subst_coeffMul, subst_powerFirstQuot, pw]
    ipra_scope k sh Δ shifting [q, F, R, S, w, h]
    let mul := coeffMul q' F' R' S'
    let add := coeffAdd q' F'
    let wh := add w' h'
    let wk := coeffPower q' F' R' S' w' k
    let q1 := powerFirstQuot q' F' R' S' w' h' k
    have p1 : Δ ⊢[PRAAx] coeffPower q' F' R' S' wh (succ k) ≐
        mul (add wk (mul h' q1)) wh :=
      (coeff_power_succ q' F' R' S' wh k).eqTrans (mul_pair_congr q' F' R' S' ih (.eqRefl _))
    have p2 : Δ ⊢[PRAAx] mul (add wk (mul h' q1)) wh ≐
        add (add (mul wk w') (mul wk h')) (mul h' (mul q1 wh)) :=
      (add_mul_vec q' F' R' S' wk (mul h' q1) wh pos).eqTrans
        (sum_congr q' F' (mul_add_vec q' F' R' S' wk w' h' pos) (coeff_mul_assoc q' F' R' S' h' q1 wh hq hF hR))
    have p3 : Δ ⊢[PRAAx] add (add (mul wk w') (mul wk h')) (mul h' (mul q1 wh)) ≐
        add (coeffPower q' F' R' S' w' (succ k)) (mul h' (add wk (mul q1 wh))) := by
      have p3a := sum_congr q' F' (sum_congr q' F' (coeff_power_succ q' F' R' S' w' k).eqSymm
        (coeff_mul_comm q' F' R' S' wk h' pos hF)) (.eqRefl (mul h' (mul q1 wh)))
      refine p3a.eqTrans ((add_assoc_vec q' F' _ (mul h' wk) (mul h' (mul q1 wh)) pos).eqTrans ?_)
      exact sum_congr q' F' (.eqRefl _) (mul_add_vec q' F' R' S' h' wk (mul q1 wh) pos).eqSymm
    exact p1.eqTrans (p2.eqTrans (p3.eqTrans
      (sum_congr q' F' (.eqRefl _) (mul_pair_congr q' F' R' S' (.eqRefl _)
        (powerFirstQuot_succ q' F' R' S' w' h' k).eqSymm))))

private def ptStep : PTm 3 :=
  let qF := fstT (fstT (var 2))
  let rs := sndT (fstT (var 2))
  let wh := sndT (var 2)
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  coeffAdd q F (coeffScale q F (var 0) (coeffPower q F R S (fstT wh) (pred (var 0))))
    (coeffMul q F R S (var 1) (coeffAdd q F (fstT wh) (sndT wh)))

/-- Second-order Taylor quotient `Q₂(i)` satisfying `(w + h)^i = w^i + (i · w^{i-1}) h + h² · Q₂(i)`. -/
def powerTaylorQuot (q F R S w h i : PTm n) := ap2 (rec2 pfStart ptStep) i (pqData q F R S w h)
omit [Coefficients] in
ipra_subst powerTaylorQuot [subst_ap2, subst_pqData]

theorem powerTaylorQuot_zero (q F R S w h : PTm n) :
    Γ ⊢[PRAAx] powerTaylorQuot q F R S w h zero ≐ coeffZero q F := by
  refine (rec2_zero pfStart ptStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 pfStart (pqData q F R S w h) ≐ _
  ipra_eval [inst1, pfStart, pqData, subst_coeffZero]

theorem powerTaylorQuot_succ (q F R S w h i : PTm n) :
    Γ ⊢[PRAAx] powerTaylorQuot q F R S w h (succ i) ≐
      coeffAdd q F (coeffScale q F i (coeffPower q F R S w (pred i)))
        (coeffMul q F R S (powerTaylorQuot q F R S w h i) (coeffAdd q F w h)) := by
  refine (rec2_succ pfStart ptStep i _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 ptStep i (powerTaylorQuot q F R S w h i) (pqData q F R S w h) ≐ _
  ipra_eval [ptStep, pqData, subst_coeffAdd, subst_coeffMul, subst_coeffScale, subst_coeffPower]

theorem powerTaylorQuot_red (q F R S w h i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) :
    Γ ⊢[PRAAx] coeffScale q F one (powerTaylorQuot q F R S w h i) ≐
      powerTaylorQuot q F R S w h i := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct i using [subst_coeffScale, subst_powerTaylorQuot]
  · ipra_rw [powerTaylorQuot_zero] using [subst_coeffScale]
    exact scalar_zero_vec q F one
  · ipra_step [ih] with [pos] using [subst_coeffScale, subst_powerTaylorQuot]
    ipra_rw [powerTaylorQuot_succ] using [subst_coeffScale]
    exact coeff_scale_one_add _ _ _ _ pos (coeff_scale_one_scale _ _ _ _ pos)
      (one_product _ _ _ _ _ _ pos)

theorem coeff_power_taylor [ModularCoefficients] (q F R S w h i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffAdd q F w h) i ≐
      coeffAdd q F
        (coeffAdd q F (coeffPower q F R S w i)
          (coeffMul q F R S (coeffScale q F i (coeffPower q F R S w (pred i))) h))
        (coeffMul q F R S (coeffMul q F R S h h) (powerTaylorQuot q F R S w h i)) := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct i using [subst_coeffPower, subst_coeffAdd, subst_coeffMul, subst_coeffScale, subst_powerTaylorQuot]
  · have h0 : Γ ⊢[PRAAx] coeffScale q F zero (coeffPower q F R S w (pred zero)) ≐ coeffZero q F :=
      coeff_scale_zero q F _ pos
    have ht1 : Γ ⊢[PRAAx] coeffAdd q F (coeffPower q F R S w zero)
        (coeffMul q F R S (coeffScale q F zero (coeffPower q F R S w (pred zero))) h) ≐
        coeffUnit q F R S :=
      (sum_congr q F (coeff_power_zero q F R S w)
        ((mul_pair_congr q F R S h0 (.eqRefl h)).eqTrans (empty_left_product q F R S h))).eqTrans
        (coeff_add_zero_of_red q F (coeffUnit q F R S) pos (coeff_unit_one q F R S hq hF hR))
    have ht2 : Γ ⊢[PRAAx] coeffMul q F R S (coeffMul q F R S h h) (powerTaylorQuot q F R S w h zero) ≐
        coeffZero q F :=
      (mul_pair_congr q F R S (.eqRefl _) (powerTaylorQuot_zero q F R S w h)).eqTrans
        (empty_product q F R S _)
    refine (coeff_power_zero q F R S (coeffAdd q F w h)).eqTrans ?_
    refine ht1.eqSymm.eqTrans ?_
    refine (coeff_add_zero_of_red q F _ pos ?_).eqSymm.eqTrans (sum_congr q F (.eqRefl _) ht2.eqSymm)
    exact coeff_scale_one_add q F (coeffPower q F R S w zero) _ pos
      ((scalar_right_congr q F one (coeff_power_zero q F R S w)).eqTrans
        ((coeff_unit_one q F R S hq hF hR).eqTrans (coeff_power_zero q F R S w).eqSymm))
      (one_product q F R S _ h pos)
  · ipra_step [ih] with [hq, hF, hR, pos] using
      [subst_coeffPower, subst_coeffAdd, subst_coeffMul, subst_coeffScale, subst_powerTaylorQuot, pw]
    ipra_scope k sh Δ shifting [q, F, R, S, w, h]
    let mul := coeffMul q' F' R' S'
    let add := coeffAdd q' F'
    let wh := add w' h'
    let wk := coeffPower q' F' R' S' w' k
    let dk := coeffScale q' F' k (coeffPower q' F' R' S' w' (pred k))
    let q2 := powerTaylorQuot q' F' R' S' w' h' k
    have hdkw : Δ ⊢[PRAAx] add (mul wk h') (mul (mul dk w') h') ≐
        mul (coeffScale q' F' (succ k) wk) h' := by
      have hsucc : Δ ⊢[PRAAx] add wk (mul dk w') ≐ coeffScale q' F' (succ k) wk := by
        ipra_cases (zero_or_succ k) as [kz, ksucc] with [hq, hF, hR, pos]
        · have hdz := (coeff_scale_congr_scalar q' F' (coeffPower q' F' R' S' w' (pred k)) kz).eqTrans
            (coeff_scale_zero q' F' _ pos)
          have hwz := coeff_add_zero_of_red q' F' wk pos (one_fixes_power q' F' R' S' w' k hq hF hR)
          have hadd := (sum_congr q' F' (.eqRefl _) ((mul_pair_congr q' F' R' S' hdz (.eqRefl _)).eqTrans
            (empty_left_product q' F' R' S' w'))).eqTrans hwz
          exact hadd.eqTrans ((one_fixes_power q' F' R' S' w' k hq hF hR).eqSymm.eqTrans
            (coeff_scale_congr_scalar q' F' wk (congrSucc kz)).eqSymm)
        · let Δs := (k ≐ succ (pred k)) :: Δ
          have hkpos : Δs ⊢[PRAAx] k ≐ succ (pred k) :=
            Common.pos_of_one_le (Order.zero_lt_of_eq_succ ksucc)
          have hwk' : Δs ⊢[PRAAx] mul (coeffPower q' F' R' S' w' (pred k)) w' ≐ wk :=
            (coeff_power_succ q' F' R' S' w' (pred k)).eqSymm.eqTrans
              (coeff_power_congr q' F' R' S' (.eqRefl _) hkpos.eqSymm)
          have hdm := (coeff_scalar_left q' F' R' S' k _ w' pos).eqTrans
            (scalar_right_congr q' F' k hwk')
          have h1k : Δs ⊢[PRAAx] one + k ≐ succ k := by ipra_ring
          have hone := (scalar_add_vec q' F' one k wk pos).eqSymm.eqTrans
            (coeff_scale_congr_scalar q' F' wk h1k)
          exact (sum_congr q' F' (one_fixes_power q' F' R' S' w' k hq hF hR).eqSymm hdm).eqTrans hone
      exact (add_mul_vec q' F' R' S' wk (mul dk w') h' pos).eqSymm.eqTrans
        (mul_pair_congr q' F' R' S' hsucc (.eqRefl _))
    have p1 : Δ ⊢[PRAAx] coeffPower q' F' R' S' wh (succ k) ≐
        mul (add (add wk (mul dk h')) (mul (mul h' h') q2)) wh :=
      (coeff_power_succ q' F' R' S' wh k).eqTrans (mul_pair_congr q' F' R' S' ih (.eqRefl _))
    have p2 : Δ ⊢[PRAAx] mul (add (add wk (mul dk h')) (mul (mul h' h') q2)) wh ≐
        add (add (mul wk w') (mul wk h'))
          (add (add (mul (mul dk h') w') (mul (mul dk h') h')) (mul (mul h' h') (mul q2 wh))) := by
      have stepA := add_mul_vec q' F' R' S' (add wk (mul dk h')) (mul (mul h' h') q2) wh pos
      have stepB := add_mul_vec q' F' R' S' wk (mul dk h') wh pos
      have sw := sum_congr q' F' (mul_add_vec q' F' R' S' wk w' h' pos)
        (mul_add_vec q' F' R' S' (mul dk h') w' h' pos)
      exact stepA.eqTrans ((sum_congr q' F' (stepB.eqTrans sw)
        (coeff_mul_assoc q' F' R' S' (mul h' h') q2 wh hq hF hR)).eqTrans
          (add_assoc_vec q' F' (add (mul wk w') (mul wk h'))
            (add (mul (mul dk h') w') (mul (mul dk h') h')) (mul (mul h' h') (mul q2 wh)) pos))
    have hdkw_assoc : Δ ⊢[PRAAx] mul (mul dk h') w' ≐ mul (mul dk w') h' :=
      (coeff_mul_assoc q' F' R' S' dk h' w' hq hF hR).eqTrans
        ((mul_pair_congr q' F' R' S' (.eqRefl _) (coeff_mul_comm q' F' R' S' h' w' pos hF)).eqTrans
          (coeff_mul_assoc q' F' R' S' dk w' h' hq hF hR).eqSymm)
    have hdkh_assoc : Δ ⊢[PRAAx] mul (mul dk h') h' ≐ mul (mul h' h') dk :=
      (coeff_mul_assoc q' F' R' S' dk h' h' hq hF hR).eqTrans
        (coeff_mul_comm q' F' R' S' dk (mul h' h') pos hF)
    have hregrp : Δ ⊢[PRAAx]
        add (add (mul wk w') (mul wk h'))
          (add (add (mul (mul dk w') h') (mul (mul h' h') dk)) (mul (mul h' h') (mul q2 wh))) ≐
        add (add (coeffPower q' F' R' S' w' (succ k)) (add (mul wk h') (mul (mul dk w') h')))
          (add (mul (mul h' h') dk) (mul (mul h' h') (mul q2 wh))) := by
      have s1 := sum_congr q' F' (sum_congr q' F' (coeff_power_succ q' F' R' S' w' k).eqSymm (.eqRefl (mul wk h')))
        (add_assoc_vec q' F' (mul (mul dk w') h') (mul (mul h' h') dk) (mul (mul h' h') (mul q2 wh)) pos)
      have s2 : Δ ⊢[PRAAx] add (add (coeffPower q' F' R' S' w' (succ k)) (mul wk h'))
          (add (mul (mul dk w') h') (add (mul (mul h' h') dk) (mul (mul h' h') (mul q2 wh)))) ≐
          add (coeffPower q' F' R' S' w' (succ k))
            (add (add (mul wk h') (mul (mul dk w') h'))
              (add (mul (mul h' h') dk) (mul (mul h' h') (mul q2 wh)))) :=
        (add_assoc_vec q' F' _ _ _ pos).eqTrans
          (sum_congr q' F' (.eqRefl _) (add_assoc_vec q' F' _ _ _ pos).eqSymm)
      exact s1.eqTrans (s2.eqTrans (add_assoc_vec q' F' _ _ _ pos).eqSymm)
    have htail : Δ ⊢[PRAAx] add (mul (mul h' h') dk) (mul (mul h' h') (mul q2 wh)) ≐
        mul (mul h' h') (powerTaylorQuot q' F' R' S' w' h' (succ k)) :=
      (mul_add_vec q' F' R' S' (mul h' h') dk (mul q2 wh) pos).eqSymm.eqTrans
        (mul_pair_congr q' F' R' S' (.eqRefl _) (powerTaylorQuot_succ q' F' R' S' w' h' k).eqSymm)
    have p3 := sum_congr q' F' (.eqRefl (add (mul wk w') (mul wk h')))
      (sum_congr q' F' (sum_congr q' F' hdkw_assoc hdkh_assoc) (.eqRefl (mul (mul h' h') (mul q2 wh))))
    have hdkwSucc : Δ ⊢[PRAAx] add (mul wk h') (mul (mul dk w') h') ≐
        mul (coeffScale q' F' (succ k) (coeffPower q' F' R' S' w' (pred (succ k)))) h' :=
      hdkw.eqTrans (mul_pair_congr q' F' R' S'
        (scalar_right_congr q' F' (succ k)
          (coeff_power_congr q' F' R' S' (.eqRefl w') (pred_succ k).eqSymm)) (.eqRefl h'))
    exact p1.eqTrans (p2.eqTrans (p3.eqTrans (hregrp.eqTrans
      (sum_congr q' F' (sum_congr q' F' (.eqRefl _) hdkwSucc) htail))))

/-- Packed data `(q, F, R, S, w, h, A)` for packed polynomial Taylor quotients. -/
def pwhData (q F R S w h A : PTm n) := pairT (pqData q F R S w h) A
omit [Coefficients] in
ipra_subst pwhData [subst_pqData]

private def pfQuotTerm : PTm 2 :=
  let pq := fstT (var 1)
  let A := sndT (var 1)
  let qF := fstT (fstT pq)
  let rs := sndT (fstT pq)
  let wh := sndT pq
  coeffScale (fstT qF) (sndT qF) (entry A (var 0))
    (powerFirstQuot (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT wh) (sndT wh) (var 0))

/-- Packed first-order difference quotient `F₁` satisfying `f(w + h) = f(w) + h · F₁`. -/
def packedFirstQuot (q F R S w h M A : PTm n) :=
  coeffSum pfQuotTerm q F M (pwhData q F R S w h A)
omit [Coefficients] in
ipra_subst packedFirstQuot [subst_coeffSum, subst_pwhData]

theorem pfQuotTerm_at (q F R S w h A i : PTm n) :
    Γ ⊢[PRAAx] inst2 pfQuotTerm i (pwhData q F R S w h A) ≐
      coeffScale q F (entry A i) (powerFirstQuot q F R S w h i) := by
  ipra_eval [pfQuotTerm, pwhData, pqData, subst_coeffScale, subst_entry, subst_powerFirstQuot]

theorem packedFirstQuot_reduced (q F R S w h M A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (packedFirstQuot q F R S w h M A) ≐
      packedFirstQuot q F R S w h M A := by
  refine fold_scale pfQuotTerm pfQuotTerm q F one M _ _ hq ?_
  ipra_enter [_hi] with [hq] using [subst_pwhData]
  exact (scalar_right_congr _ _ _ (pfQuotTerm_at _ _ _ _ _ _ _ _)).eqTrans
    ((coeff_scale_one_scale _ _ _ _ hq).eqTrans (pfQuotTerm_at _ _ _ _ _ _ _ _).eqSymm)

private def pfProdTerm : PTm 2 :=
  let pq := fstT (var 1)
  let A := sndT (var 1)
  let qF := fstT (fstT pq)
  let rs := sndT (fstT pq)
  let wh := sndT pq
  let q := fstT qF; let F := sndT qF; let R := fstT rs; let S := sndT rs
  coeffMul q F R S (sndT wh) (coeffScale q F (entry A (var 0))
    (powerFirstQuot q F R S (fstT wh) (sndT wh) (var 0)))

private theorem pfProdTerm_at (q F R S w h A i : PTm n) :
    Γ ⊢[PRAAx] inst2 pfProdTerm i (pwhData q F R S w h A) ≐
      coeffMul q F R S h (coeffScale q F (entry A i) (powerFirstQuot q F R S w h i)) := by
  ipra_eval [pfProdTerm, pwhData, pqData, subst_coeffMul, subst_coeffScale, subst_entry,
    subst_powerFirstQuot]

theorem packed_eval_add_first (q F R S w h M A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] packedEval q F R S (coeffAdd q F w h) M A ≐
      coeffAdd q F (packedEval q F R S w M A)
        (coeffMul q F R S h (packedFirstQuot q F R S w h M A)) := by
  have pos := le_trans Common.one_le_two hq
  have hmul : Γ ⊢[PRAAx] coeffMul q F R S h (packedFirstQuot q F R S w h M A) ≐
      coeffSum pfProdTerm q F M (pwhData q F R S w h A) := by
    refine fold_product pfQuotTerm pfProdTerm q F R S h M _ _ pos ?_
    ipra_enter [_hi] using [subst_pwhData]
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) (pfQuotTerm_at _ _ _ _ _ _ _ _)).eqTrans
      (pfProdTerm_at _ _ _ _ _ _ _ _).eqSymm
  refine Prf.eqTrans ?_ (sum_congr q F (.eqRefl _) hmul.eqSymm)
  refine fold_add packedEvalTerm pfProdTerm packedEvalTerm q F M _ _ _ pos ?_
  ipra_enter [_hi] with [hq, hF, hR, pos] using [subst_crossData, subst_pwhData, subst_coeffAdd, pw]
  refine (monic_eval_term _ _ _ _ _ _ _).eqTrans ?_
  refine (scalar_right_congr _ _ _ (coeff_power_add_first _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans ?_
  exact sum_congr _ _ (monic_eval_term _ _ _ _ _ _ _).eqSymm
    ((coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqSymm.eqTrans (pfProdTerm_at _ _ _ _ _ _ _ _).eqSymm)

private def ptQuotTerm : PTm 2 :=
  let pq := fstT (var 1)
  let A := sndT (var 1)
  let qF := fstT (fstT pq)
  let rs := sndT (fstT pq)
  let wh := sndT pq
  coeffScale (fstT qF) (sndT qF) (entry A (var 0))
    (powerTaylorQuot (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT wh) (sndT wh) (var 0))

/-- Packed second-order Taylor quotient `F₂` satisfying
`f(w + h) = (f(w) + f'(w) · h) + h² · F₂`. -/
def packedTaylorQuot (q F R S w h M A : PTm n) :=
  coeffSum ptQuotTerm q F M (pwhData q F R S w h A)
omit [Coefficients] in
ipra_subst packedTaylorQuot [subst_coeffSum, subst_pwhData]

theorem ptQuotTerm_at (q F R S w h A i : PTm n) :
    Γ ⊢[PRAAx] inst2 ptQuotTerm i (pwhData q F R S w h A) ≐
      coeffScale q F (entry A i) (powerTaylorQuot q F R S w h i) := by
  ipra_eval [ptQuotTerm, pwhData, pqData, subst_coeffScale, subst_entry, subst_powerTaylorQuot]

theorem packedTaylorQuot_reduced (q F R S w h M A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (packedTaylorQuot q F R S w h M A) ≐
      packedTaylorQuot q F R S w h M A := by
  refine fold_scale ptQuotTerm ptQuotTerm q F one M _ _ hq ?_
  ipra_enter [_hi] with [hq] using [subst_pwhData]
  exact (scalar_right_congr _ _ _ (ptQuotTerm_at _ _ _ _ _ _ _ _)).eqTrans
    ((coeff_scale_one_scale _ _ _ _ hq).eqTrans (ptQuotTerm_at _ _ _ _ _ _ _ _).eqSymm)

private def ptProdTerm : PTm 2 :=
  let pq := fstT (var 1)
  let A := sndT (var 1)
  let qF := fstT (fstT pq)
  let rs := sndT (fstT pq)
  let wh := sndT pq
  let q := fstT qF; let F := sndT qF; let R := fstT rs; let S := sndT rs
  coeffMul q F R S (coeffMul q F R S (sndT wh) (sndT wh))
    (coeffScale q F (entry A (var 0)) (powerTaylorQuot q F R S (fstT wh) (sndT wh) (var 0)))

private theorem ptProdTerm_at (q F R S w h A i : PTm n) :
    Γ ⊢[PRAAx] inst2 ptProdTerm i (pwhData q F R S w h A) ≐
      coeffMul q F R S (coeffMul q F R S h h)
        (coeffScale q F (entry A i) (powerTaylorQuot q F R S w h i)) := by
  ipra_eval [ptProdTerm, pwhData, pqData, subst_coeffMul, subst_coeffScale, subst_entry,
    subst_powerTaylorQuot]

private def ptLinearTerm : PTm 2 :=
  let pq := fstT (var 1)
  let A := sndT (var 1)
  let qF := fstT (fstT pq)
  let rs := sndT (fstT pq)
  let wh := sndT pq
  let q := fstT qF; let F := sndT qF; let R := fstT rs; let S := sndT rs
  coeffAdd q F
    (coeffScale q F (entry A (var 0)) (coeffPower q F R S (fstT wh) (var 0)))
    (coeffMul q F R S (sndT wh)
      (coeffScale q F (var 0 * entry A (var 0)) (coeffPower q F R S (fstT wh) (pred (var 0)))))

private theorem ptLinearTerm_at (q F R S w h A i : PTm n) :
    Γ ⊢[PRAAx] inst2 ptLinearTerm i (pwhData q F R S w h A) ≐
      coeffAdd q F
        (coeffScale q F (entry A i) (coeffPower q F R S w i))
        (coeffMul q F R S h (coeffScale q F (i * entry A i) (coeffPower q F R S w (pred i)))) := by
  ipra_eval [ptLinearTerm, pwhData, pqData, subst_coeffAdd, subst_coeffMul, subst_coeffScale,
    subst_entry, subst_coeffPower]

private def ptDerivMulTerm : PTm 2 :=
  let pq := fstT (var 1)
  let A := sndT (var 1)
  let qF := fstT (fstT pq)
  let rs := sndT (fstT pq)
  let wh := sndT pq
  let q := fstT qF; let F := sndT qF; let R := fstT rs; let S := sndT rs
  coeffMul q F R S (sndT wh)
    (coeffScale q F (var 0 * entry A (var 0)) (coeffPower q F R S (fstT wh) (pred (var 0))))

private theorem ptDerivMulTerm_at (q F R S w h A i : PTm n) :
    Γ ⊢[PRAAx] inst2 ptDerivMulTerm i (pwhData q F R S w h A) ≐
      coeffMul q F R S h (coeffScale q F (i * entry A i) (coeffPower q F R S w (pred i))) := by
  ipra_eval [ptDerivMulTerm, pwhData, pqData, subst_coeffMul, subst_coeffScale, subst_entry,
    subst_coeffPower]

theorem packed_eval_taylor [ModularCoefficients] (q F R S w h M A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] packedEval q F R S (coeffAdd q F w h) M A ≐
      coeffAdd q F
        (coeffAdd q F (packedEval q F R S w M A)
          (coeffMul q F R S (packedDeriv q F R S w M A) h))
        (coeffMul q F R S (coeffMul q F R S h h) (packedTaylorQuot q F R S w h M A)) := by
  have pos := le_trans Common.one_le_two hq
  have hderiv : Γ ⊢[PRAAx] coeffMul q F R S (packedDeriv q F R S w M A) h ≐
      coeffSum ptDerivMulTerm q F M (pwhData q F R S w h A) := by
    refine (coeff_mul_comm q F R S _ h pos hF).eqTrans ?_
    refine fold_product packedDerivTerm ptDerivMulTerm q F R S h M _ _ pos ?_
    ipra_enter [_hi] using [subst_crossData, subst_pwhData]
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) (packed_deriv_term _ _ _ _ _ _ _)).eqTrans
      (ptDerivMulTerm_at _ _ _ _ _ _ _ _).eqSymm
  have hlin : Γ ⊢[PRAAx] coeffSum ptLinearTerm q F M (pwhData q F R S w h A) ≐
      coeffAdd q F (packedEval q F R S w M A) (coeffMul q F R S (packedDeriv q F R S w M A) h) := by
    refine Prf.eqTrans ?_ (sum_congr q F (.eqRefl _) hderiv.eqSymm)
    refine fold_add packedEvalTerm ptDerivMulTerm ptLinearTerm q F M _ _ _ pos ?_
    ipra_enter [_hi] using [subst_crossData, subst_pwhData]
    exact (ptLinearTerm_at _ _ _ _ _ _ _ _).eqTrans
      (sum_congr _ _ (monic_eval_term _ _ _ _ _ _ _).eqSymm (ptDerivMulTerm_at _ _ _ _ _ _ _ _).eqSymm)
  have htail : Γ ⊢[PRAAx] coeffMul q F R S (coeffMul q F R S h h) (packedTaylorQuot q F R S w h M A) ≐
      coeffSum ptProdTerm q F M (pwhData q F R S w h A) := by
    refine fold_product ptQuotTerm ptProdTerm q F R S (coeffMul q F R S h h) M _ _ pos ?_
    ipra_enter [_hi] using [subst_pwhData]
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) (ptQuotTerm_at _ _ _ _ _ _ _ _)).eqTrans
      (ptProdTerm_at _ _ _ _ _ _ _ _).eqSymm
  refine Prf.eqTrans ?_ (sum_congr q F hlin htail.eqSymm)
  refine fold_add ptLinearTerm ptProdTerm packedEvalTerm q F M _ _ _ pos ?_
  ipra_enter [_hi] with [hq, hF, hR, pos] using [subst_crossData, subst_pwhData, subst_coeffAdd, pw]
  ipra_scope i sh Δ shifting [q, F, R, S, w, h, A]
  have hdeg : Δ ⊢[PRAAx] coeffScale q' F' (entry A' i)
      (coeffScale q' F' i (coeffPower q' F' R' S' w' (pred i))) ≐
      coeffScale q' F' (i * entry A' i) (coeffPower q' F' R' S' w' (pred i)) :=
    (scale_mul q' F' (entry A' i) i _ pos).eqTrans
      (by ipra_rw [mul_comm (entry A' i) i] using [subst_coeffScale])
  have hterm := (monic_eval_term q' F' R' S' (coeffAdd q' F' w' h') A' i).eqTrans
    (scalar_right_congr q' F' (entry A' i) (coeff_power_taylor q' F' R' S' w' h' i hq hF hR))
  have hexp : Δ ⊢[PRAAx] coeffScale q' F' (entry A' i)
      (coeffAdd q' F' (coeffAdd q' F' (coeffPower q' F' R' S' w' i)
        (coeffMul q' F' R' S' (coeffScale q' F' i (coeffPower q' F' R' S' w' (pred i))) h'))
        (coeffMul q' F' R' S' (coeffMul q' F' R' S' h' h') (powerTaylorQuot q' F' R' S' w' h' i))) ≐
      coeffAdd q' F' (coeffAdd q' F' (coeffScale q' F' (entry A' i) (coeffPower q' F' R' S' w' i))
        (coeffMul q' F' R' S' h' (coeffScale q' F' (i * entry A' i) (coeffPower q' F' R' S' w' (pred i)))))
        (coeffMul q' F' R' S' (coeffMul q' F' R' S' h' h')
          (coeffScale q' F' (entry A' i) (powerTaylorQuot q' F' R' S' w' h' i))) := by
    refine (scalar_sum_vec q' F' (entry A' i) _ _ pos).eqTrans (sum_congr q' F' ?_ ?_)
    · refine (scalar_sum_vec q' F' (entry A' i) _ _ pos).eqTrans (sum_congr q' F' (.eqRefl _) ?_)
      refine (coeff_scalar_left q' F' R' S' (entry A' i) _ h' pos).eqSymm.eqTrans ?_
      exact (coeff_mul_comm q' F' R' S' _ h' pos hF).eqTrans (mul_pair_congr _ _ _ _ (.eqRefl _) hdeg)
    · exact (coeff_scalar_right q' F' R' S' (entry A' i) (coeffMul q' F' R' S' h' h')
        (powerTaylorQuot q' F' R' S' w' h' i) pos hF).eqSymm
  exact hterm.eqTrans (hexp.eqTrans
    (sum_congr q' F' (ptLinearTerm_at q' F' R' S' w' h' A' i).eqSymm
      (ptProdTerm_at q' F' R' S' w' h' A' i).eqSymm))

private def pdQuotTerm : PTm 2 :=
  let pq := fstT (var 1)
  let A := sndT (var 1)
  let qF := fstT (fstT pq)
  let rs := sndT (fstT pq)
  let wh := sndT pq
  coeffScale (fstT qF) (sndT qF) (var 0 * entry A (var 0))
    (powerFirstQuot (fstT qF) (sndT qF) (fstT rs) (sndT rs) (fstT wh) (sndT wh) (pred (var 0)))

/-- Packed first-order difference quotient for `packedDeriv`, satisfying
`f'(w + h) = f'(w) + h · D₁`. -/
def packedDerivFirstQuot (q F R S w h M A : PTm n) :=
  coeffSum pdQuotTerm q F M (pwhData q F R S w h A)
omit [Coefficients] in
ipra_subst packedDerivFirstQuot [subst_coeffSum, subst_pwhData]

theorem pdQuotTerm_at (q F R S w h A i : PTm n) :
    Γ ⊢[PRAAx] inst2 pdQuotTerm i (pwhData q F R S w h A) ≐
      coeffScale q F (i * entry A i) (powerFirstQuot q F R S w h (pred i)) := by
  ipra_eval [pdQuotTerm, pwhData, pqData, subst_coeffScale, subst_entry, subst_powerFirstQuot]

theorem packedDerivFirstQuot_reduced (q F R S w h M A : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coeffScale q F one (packedDerivFirstQuot q F R S w h M A) ≐
      packedDerivFirstQuot q F R S w h M A := by
  refine fold_scale pdQuotTerm pdQuotTerm q F one M _ _ hq ?_
  ipra_enter [_hi] with [hq] using [subst_pwhData]
  exact (scalar_right_congr _ _ _ (pdQuotTerm_at _ _ _ _ _ _ _ _)).eqTrans
    ((coeff_scale_one_scale _ _ _ _ hq).eqTrans (pdQuotTerm_at _ _ _ _ _ _ _ _).eqSymm)

private def pdProdTerm : PTm 2 :=
  let pq := fstT (var 1)
  let A := sndT (var 1)
  let qF := fstT (fstT pq)
  let rs := sndT (fstT pq)
  let wh := sndT pq
  let q := fstT qF; let F := sndT qF; let R := fstT rs; let S := sndT rs
  coeffMul q F R S (sndT wh) (coeffScale q F (var 0 * entry A (var 0))
    (powerFirstQuot q F R S (fstT wh) (sndT wh) (pred (var 0))))

private theorem pdProdTerm_at (q F R S w h A i : PTm n) :
    Γ ⊢[PRAAx] inst2 pdProdTerm i (pwhData q F R S w h A) ≐
      coeffMul q F R S h (coeffScale q F (i * entry A i) (powerFirstQuot q F R S w h (pred i))) := by
  ipra_eval [pdProdTerm, pwhData, pqData, subst_coeffMul, subst_coeffScale, subst_entry,
    subst_powerFirstQuot]

theorem packed_deriv_add_first (q F R S w h M A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] packedDeriv q F R S (coeffAdd q F w h) M A ≐
      coeffAdd q F (packedDeriv q F R S w M A)
        (coeffMul q F R S h (packedDerivFirstQuot q F R S w h M A)) := by
  have pos := le_trans Common.one_le_two hq
  have hmul : Γ ⊢[PRAAx] coeffMul q F R S h (packedDerivFirstQuot q F R S w h M A) ≐
      coeffSum pdProdTerm q F M (pwhData q F R S w h A) := by
    refine fold_product pdQuotTerm pdProdTerm q F R S h M _ _ pos ?_
    ipra_enter [_hi] using [subst_pwhData]
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) (pdQuotTerm_at _ _ _ _ _ _ _ _)).eqTrans
      (pdProdTerm_at _ _ _ _ _ _ _ _).eqSymm
  refine Prf.eqTrans ?_ (sum_congr q F (.eqRefl _) hmul.eqSymm)
  refine fold_add packedDerivTerm pdProdTerm packedDerivTerm q F M _ _ _ pos ?_
  ipra_enter [_hi] with [hq, hF, hR, pos] using [subst_crossData, subst_pwhData, subst_coeffAdd, pw]
  refine (packed_deriv_term _ _ _ _ _ _ _).eqTrans ?_
  refine (scalar_right_congr _ _ _ (coeff_power_add_first _ _ _ _ _ _ _ hq hF hR)).eqTrans ?_
  refine (scalar_sum_vec _ _ _ _ _ pos).eqTrans ?_
  exact sum_congr _ _ (packed_deriv_term _ _ _ _ _ _ _).eqSymm
    ((coeff_scalar_right _ _ _ _ _ _ _ pos hF).eqSymm.eqTrans (pdProdTerm_at _ _ _ _ _ _ _ _).eqSymm)

end Taylor

/-! ## Section 2: Division-Free Joint Newton-Schulz Iteration -/

section NewtonIteration

variable [Coefficients]

/-- One division-free Newton step `w' = w - u · f(w)`. -/
def newtonNextRoot (q F R S M A w u : PTm n) :=
  coeffSub q F w (coeffMul q F R S u (packedEval q F R S w M A))
omit [Coefficients] in
ipra_subst newtonNextRoot [subst_coeffSub, subst_coeffMul, subst_packedEval]

/-- One Schultz inverse update `u' = u · (2 - f'(w') · u)`. -/
def newtonNextInv (q F R S M A w u : PTm n) :=
  let w' := newtonNextRoot q F R S M A w u
  coeffMul q F R S u (coeffSub q F (coeffScale q F two (coeffUnit q F R S))
    (coeffMul q F R S (packedDeriv q F R S w' M A) u))
omit [Coefficients] in
ipra_subst newtonNextInv [subst_newtonNextRoot, subst_coeffMul, subst_coeffSub, subst_coeffScale,
  subst_coeffUnit, subst_packedDeriv]

private def newtonStart : PTm 1 := sndT (var 0)

private def newtonData (q F R S M A : PTm n) := pairT (pairT (pairT q F) (pairT R S)) (pairT M A)
omit [Coefficients] in
ipra_subst newtonData

private def newtonParam (q F R S M A w0 u0 : PTm n) := pairT (newtonData q F R S M A) (pairT w0 u0)
omit [Coefficients] in
ipra_subst newtonParam [subst_newtonData]

private def newtonStep : PTm 3 :=
  let d := fstT (var 2)
  let qF := fstT (fstT d); let rs := sndT (fstT d); let ma := sndT d
  let q := fstT qF; let F := sndT qF; let R := fstT rs; let S := sndT rs
  let M := fstT ma; let A := sndT ma
  let w := fstT (var 1); let u := sndT (var 1)
  pairT (newtonNextRoot q F R S M A w u) (newtonNextInv q F R S M A w u)

private def newtonPair (q F R S M A w0 u0 s : PTm n) :=
  ap2 (rec2 newtonStart newtonStep) s (newtonParam q F R S M A w0 u0)
omit [Coefficients] in
ipra_subst newtonPair [subst_ap2, subst_newtonParam]

/-- Joint Newton root iterate `w_s`. -/
def newtonRoot (q F R S M A w0 u0 s : PTm n) := fstT (newtonPair q F R S M A w0 u0 s)
omit [Coefficients] in
ipra_subst newtonRoot [subst_newtonPair]

/-- Joint Schultz inverse iterate `u_s`. -/
def newtonInv (q F R S M A w0 u0 s : PTm n) := sndT (newtonPair q F R S M A w0 u0 s)
omit [Coefficients] in
ipra_subst newtonInv [subst_newtonPair]

private theorem newtonPair_zero (q F R S M A w0 u0 : PTm n) :
    Γ ⊢[PRAAx] newtonPair q F R S M A w0 u0 zero ≐ pairT w0 u0 := by
  refine (rec2_zero newtonStart newtonStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 newtonStart (newtonParam q F R S M A w0 u0) ≐ _
  ipra_eval [inst1, newtonStart, newtonParam]

private theorem newtonPair_succ (q F R S M A w0 u0 s : PTm n) :
    Γ ⊢[PRAAx] newtonPair q F R S M A w0 u0 (succ s) ≐
      pairT (newtonNextRoot q F R S M A (newtonRoot q F R S M A w0 u0 s) (newtonInv q F R S M A w0 u0 s))
        (newtonNextInv q F R S M A (newtonRoot q F R S M A w0 u0 s) (newtonInv q F R S M A w0 u0 s)) := by
  refine (rec2_succ newtonStart newtonStep s _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 newtonStep s (newtonPair q F R S M A w0 u0 s)
    (newtonParam q F R S M A w0 u0) ≐ _
  ipra_eval [newtonStep, newtonParam, newtonData, subst_newtonNextRoot, subst_newtonNextInv]

theorem newtonRoot_zero (q F R S M A w0 u0 : PTm n) :
    Γ ⊢[PRAAx] newtonRoot q F R S M A w0 u0 zero ≐ w0 :=
  (congrFst (newtonPair_zero q F R S M A w0 u0)).eqTrans (fst_pair _ _)

theorem newtonInv_zero (q F R S M A w0 u0 : PTm n) :
    Γ ⊢[PRAAx] newtonInv q F R S M A w0 u0 zero ≐ u0 :=
  (congrSnd (newtonPair_zero q F R S M A w0 u0)).eqTrans (snd_pair _ _)

theorem newtonRoot_succ (q F R S M A w0 u0 s : PTm n) :
    Γ ⊢[PRAAx] newtonRoot q F R S M A w0 u0 (succ s) ≐
      newtonNextRoot q F R S M A (newtonRoot q F R S M A w0 u0 s) (newtonInv q F R S M A w0 u0 s) :=
  (congrFst (newtonPair_succ q F R S M A w0 u0 s)).eqTrans (fst_pair _ _)

theorem newtonInv_succ (q F R S M A w0 u0 s : PTm n) :
    Γ ⊢[PRAAx] newtonInv q F R S M A w0 u0 (succ s) ≐
      newtonNextInv q F R S M A (newtonRoot q F R S M A w0 u0 s) (newtonInv q F R S M A w0 u0 s) :=
  (congrSnd (newtonPair_succ q F R S M A w0 u0 s)).eqTrans (snd_pair _ _)

/-- Exact single-step quadratic convergence of residual and inverse defect in `(z)`. -/
theorem newton_step_quadratic [ModularCoefficients] [UnitalCoefficients] (q F R S M A w u z a b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hw : Γ ⊢[PRAAx] coeffScale q F one w ≐ w)
    (hf : Γ ⊢[PRAAx] packedEval q F R S w M A ≐ coeffMul q F R S z a)
    (hinv : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (packedDeriv q F R S w M A) u) ≐ coeffMul q F R S z b) :
    let w' := newtonNextRoot q F R S M A w u
    let u' := newtonNextInv q F R S M A w u
    let fw := packedEval q F R S w M A
    let h := coeffNeg q F (coeffMul q F R S u fw)
    let Q := packedTaylorQuot q F R S w h M A
    let D := packedDerivFirstQuot q F R S w h M A
    let mul := coeffMul q F R S
    let e := coeffAdd q F b (mul (mul u a) (mul D u))
    Γ ⊢[PRAAx] coeffScale q F one w' ≐ w' ⋏
      coeffScale q F one u' ≐ u' ⋏
      w' ≐ coeffAdd q F w (mul z (coeffNeg q F (mul u a))) ⋏
      packedEval q F R S w' M A ≐
        mul (mul z z) (coeffAdd q F (mul b a) (mul (mul (mul u a) (mul u a)) Q)) ⋏
      coeffSub q F (coeffUnit q F R S) (mul (packedDeriv q F R S w' M A) u') ≐
        mul (mul z z) (mul e e) := by
  intro w' u' fw h Q D mul e
  have pos := le_trans Common.one_le_two hq
  have hunitRed : Γ ⊢[PRAAx] coeffScale q F one (coeffUnit q F R S) ≐ coeffUnit q F R S :=
    coeff_unit_one q F R S hq hF hR
  have hwRed : Γ ⊢[PRAAx] coeffScale q F one w' ≐ w' := coeff_sub_red q F w _ pos hw
  have huRed : Γ ⊢[PRAAx] coeffScale q F one u' ≐ u' := one_product q F R S _ _ pos
  have hStepW : Γ ⊢[PRAAx] w' ≐ coeffAdd q F w (mul z (coeffNeg q F (mul u a))) := by
    have p1 : Γ ⊢[PRAAx] mul u fw ≐ mul z (mul u a) :=
      (mul_pair_congr q F R S (.eqRefl u) hf).eqTrans (coeff_mul_assoc_swap12 q F R S u z a hq hF hR)
    have p2 : Γ ⊢[PRAAx] h ≐ mul z (coeffNeg q F (mul u a)) :=
      (coeffNeg_congr q F p1).eqTrans (coeff_mul_neg_right q F R S z (mul u a) pos hF).eqSymm
    exact sum_congr q F (.eqRefl w) p2
  have hh_sq : Γ ⊢[PRAAx] mul h h ≐ mul (mul z z) (mul (mul u a) (mul u a)) := by
    have p1 : Γ ⊢[PRAAx] mul (coeffNeg q F (mul u fw)) (coeffNeg q F (mul u fw)) ≐
        mul (mul u fw) (mul u fw) :=
      (coeff_mul_neg_left q F R S _ _ pos).eqTrans
        ((coeffNeg_congr q F (coeff_mul_neg_right q F R S _ _ pos hF)).eqTrans
          (coeff_neg_neg_of_red q F (mul (mul u fw) (mul u fw)) pos (one_product q F R S _ _ pos)))
    have hufw : Γ ⊢[PRAAx] mul u fw ≐ mul z (mul u a) :=
      (mul_pair_congr q F R S (.eqRefl u) hf).eqTrans (coeff_mul_assoc_swap12 q F R S u z a hq hF hR)
    exact p1.eqTrans ((mul_pair_congr q F R S hufw hufw).eqTrans
      (coeff_mul_pair_swap q F R S z (mul u a) z (mul u a) hq hF hR))
  have hEvalW' : Γ ⊢[PRAAx] packedEval q F R S w' M A ≐
      mul (mul z z) (coeffAdd q F (mul b a) (mul (mul (mul u a) (mul u a)) Q)) := by
    have hTay := packed_eval_taylor q F R S w h M A hq hF hR
    have hlin : Γ ⊢[PRAAx] coeffAdd q F fw (mul (packedDeriv q F R S w M A) h) ≐
        mul (mul z z) (mul b a) := by
      have pA : Γ ⊢[PRAAx] coeffAdd q F fw (mul (packedDeriv q F R S w M A) h) ≐
          coeffSub q F (mul (coeffUnit q F R S) fw) (mul (mul (packedDeriv q F R S w M A) u) fw) := by
        refine sum_congr q F (coeff_unit_mul_of_red q F R S fw hq hF hR
          (packed_eval_reduced q F R S w M A pos)).eqSymm ?_
        exact (coeff_mul_neg_right q F R S (packedDeriv q F R S w M A) (mul u fw) pos hF).eqTrans
          (coeffNeg_congr q F (coeff_mul_assoc q F R S (packedDeriv q F R S w M A) u fw hq hF hR).eqSymm)
      have pB := coeff_mul_sub_left q F R S (coeffUnit q F R S)
        (mul (packedDeriv q F R S w M A) u) fw pos
      exact pA.eqTrans (pB.eqSymm.eqTrans
        ((mul_pair_congr q F R S hinv hf).eqTrans (coeff_mul_pair_swap q F R S z b z a hq hF hR)))
    have hquad : Γ ⊢[PRAAx] mul (mul h h) Q ≐
        mul (mul z z) (mul (mul (mul u a) (mul u a)) Q) :=
      (mul_pair_congr q F R S hh_sq (.eqRefl Q)).eqTrans
        (coeff_mul_assoc q F R S (mul z z) (mul (mul u a) (mul u a)) Q hq hF hR)
    exact (hTay.eqTrans (sum_congr q F hlin hquad)).eqTrans
      (mul_add_vec q F R S (mul z z) (mul b a) (mul (mul (mul u a) (mul u a)) Q) pos).eqSymm
  have hInvW' : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (mul (packedDeriv q F R S w' M A) u') ≐ mul (mul z z) (mul e e) := by
    let df' := packedDeriv q F R S w' M A
    let x := mul df' u
    let r' := coeffSub q F (coeffUnit q F R S) x
    have hr'Red : Γ ⊢[PRAAx] coeffScale q F one r' ≐ r' := coeff_sub_red q F _ _ pos hunitRed
    have hxRed : Γ ⊢[PRAAx] coeffScale q F one x ≐ x := one_product q F R S _ _ pos
    have hDerivExp : Γ ⊢[PRAAx] x ≐
        coeffAdd q F (mul (packedDeriv q F R S w M A) u) (mul h (mul D u)) :=
      (mul_pair_congr q F R S (packed_deriv_add_first q F R S w h M A hq hF hR) (.eqRefl u)).eqTrans
        ((add_mul_vec q F R S (packedDeriv q F R S w M A) (mul h D) u pos).eqTrans
          (sum_congr q F (.eqRefl _) (coeff_mul_assoc q F R S h D u hq hF hR)))
    have hNegTerm : Γ ⊢[PRAAx] coeffNeg q F (mul h (mul D u)) ≐
        mul z (mul (mul u a) (mul D u)) := by
      have p1 : Γ ⊢[PRAAx] mul u fw ≐ mul z (mul u a) :=
        (mul_pair_congr q F R S (.eqRefl u) hf).eqTrans (coeff_mul_assoc_swap12 q F R S u z a hq hF hR)
      have p2 : Γ ⊢[PRAAx] coeffNeg q F (mul h (mul D u)) ≐ mul (mul u fw) (mul D u) :=
        (coeffNeg_congr q F (coeff_mul_neg_left q F R S (mul u fw) (mul D u) pos)).eqTrans
          (coeff_neg_neg_of_red q F _ pos (one_product q F R S _ _ pos))
      exact p2.eqTrans ((mul_pair_congr q F R S p1 (.eqRefl _)).eqTrans
        (coeff_mul_assoc q F R S z (mul u a) (mul D u) hq hF hR))
    have hr'_eq : Γ ⊢[PRAAx] r' ≐ mul z e := by
      refine (coeffSub_congr q F (.eqRefl _) hDerivExp).eqTrans ?_
      refine (sum_congr q F (.eqRefl _) (coeff_neg_add q F _ _ pos)).eqTrans ?_
      refine (add_assoc_vec q F (coeffUnit q F R S) _ _ pos).eqSymm.eqTrans ?_
      exact (sum_congr q F hinv hNegTerm).eqTrans (mul_add_vec q F R S z b (mul (mul u a) (mul D u)) pos).eqSymm
    have htwoSub : Γ ⊢[PRAAx] coeffSub q F (coeffScale q F two (coeffUnit q F R S)) x ≐
        coeffAdd q F (coeffUnit q F R S) r' :=
      (sum_congr q F (coeff_scale_two_of_red q F (coeffUnit q F R S) pos hunitRed) (.eqRefl _)).eqTrans
        (add_assoc_vec q F (coeffUnit q F R S) (coeffUnit q F R S) (coeffNeg q F x) pos)
    have hx_add_r : Γ ⊢[PRAAx] coeffAdd q F x r' ≐ coeffUnit q F R S :=
      (add_comm_vec q F x r').eqTrans (coeff_sub_add_cancel_of_red q F (coeffUnit q F R S) x pos hunitRed hxRed)
    have hProdId : Γ ⊢[PRAAx] coeffAdd q F (mul df' u') (mul r' r') ≐ coeffUnit q F R S := by
      have hu'Eq : Γ ⊢[PRAAx] mul df' u' ≐ mul x (coeffAdd q F (coeffUnit q F R S) r') :=
        (coeff_mul_assoc q F R S df' u _ hq hF hR).eqSymm.eqTrans
          (mul_pair_congr q F R S (.eqRefl x) htwoSub)
      have hMulSum : Γ ⊢[PRAAx] mul x (coeffAdd q F (coeffUnit q F R S) r') ≐ coeffAdd q F x (mul x r') :=
        (mul_add_vec q F R S x (coeffUnit q F R S) r' pos).eqTrans
          (sum_congr q F (coeff_mul_unit_of_red q F R S x hq hF hR hxRed) (.eqRefl _))
      refine (sum_congr q F (hu'Eq.eqTrans hMulSum) (.eqRefl _)).eqTrans ?_
      refine (add_assoc_vec q F x (mul x r') (mul r' r') pos).eqTrans ?_
      refine (sum_congr q F (.eqRefl _) ?_).eqTrans hx_add_r
      exact (add_mul_vec q F R S x r' r' pos).eqSymm.eqTrans
        ((mul_pair_congr q F R S hx_add_r (.eqRefl _)).eqTrans (coeff_unit_mul_of_red q F R S r' hq hF hR hr'Red))
    have hSubEq : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S) (mul df' u') ≐ mul r' r' :=
      (coeffSub_congr q F hProdId.eqSymm (.eqRefl _)).eqTrans
        ((sum_congr q F (add_comm_vec q F (mul df' u') (mul r' r')) (.eqRefl _)).eqTrans
          (coeff_add_sub_cancel_of_red q F (mul r' r') (mul df' u') pos
            (one_product q F R S r' r' pos) (one_product q F R S df' u' pos)))
    exact hSubEq.eqTrans ((mul_pair_congr q F R S hr'_eq hr'_eq).eqTrans
      (coeff_mul_pair_swap q F R S z e z e hq hF hR))
  exact .andI hwRed (.andI huRed (.andI hStepW (.andI hEvalW' hInvW')))

end NewtonIteration

/-! ## Section 3: Iterated Hensel Lifting and Uniqueness -/

section HenselLifting

variable [Coefficients]

private def certStart : PTm 1 := sndT (var 0)

private def certData (q F R S M A z w0 u0 a0 b0 : PTm n) :=
  pairT (pairT (newtonData q F R S M A) (pairT z (pairT w0 u0)))
    (pairT a0 (pairT b0 (pairT (coeffZero q F) (coeffUnit q F R S))))
omit [Coefficients] in
ipra_subst certData [subst_newtonData, subst_coeffZero, subst_coeffUnit]

private def certStep : PTm 3 :=
  let params := fstT (var 2)
  let nd := fstT params
  let zwu := sndT params
  let z := fstT zwu
  let wu0 := sndT zwu
  let w0 := fstT wu0
  let u0 := sndT wu0
  let qF := fstT (fstT nd)
  let rs := sndT (fstT nd)
  let ma := sndT nd
  let q := fstT qF
  let F := sndT qF
  let R := fstT rs
  let S := sndT rs
  let M := fstT ma
  let A := sndT ma
  let ws := newtonRoot q F R S M A w0 u0 (var 0)
  let us := newtonInv q F R S M A w0 u0 (var 0)
  let a := fstT (var 1)
  let b := fstT (sndT (var 1))
  let c := fstT (sndT (sndT (var 1)))
  let zp := sndT (sndT (sndT (var 1)))
  let zk := coeffMul q F R S z zp
  let fw := packedEval q F R S ws M A
  let h := coeffNeg q F (coeffMul q F R S us fw)
  let Q := packedTaylorQuot q F R S ws h M A
  let D := packedDerivFirstQuot q F R S ws h M A
  let e := coeffAdd q F b (coeffMul q F R S (coeffMul q F R S us a) (coeffMul q F R S D us))
  let a1 := coeffAdd q F (coeffMul q F R S b a)
    (coeffMul q F R S (coeffMul q F R S (coeffMul q F R S us a) (coeffMul q F R S us a)) Q)
  let b1 := coeffMul q F R S e e
  let c1 := coeffAdd q F c (coeffMul q F R S zp (coeffNeg q F (coeffMul q F R S us a)))
  let zp1 := coeffMul q F R S zp zk
  pairT a1 (pairT b1 (pairT c1 zp1))

private def newtonCert (q F R S M A z w0 u0 a0 b0 s : PTm n) :=
  ap2 (rec2 certStart certStep) s (certData q F R S M A z w0 u0 a0 b0)
omit [Coefficients] in
ipra_subst newtonCert [subst_ap2, subst_certData]

/-- Residual certificate quotient `a_s` with `f(w_s) = (z · zp_s) · a_s`. -/
def newtonWitA (q F R S M A z w0 u0 a0 b0 s : PTm n) :=
  fstT (newtonCert q F R S M A z w0 u0 a0 b0 s)
omit [Coefficients] in
ipra_subst newtonWitA [subst_newtonCert]

/-- Inverse-defect certificate quotient `b_s` with `1 - f'(w_s) u_s = (z · zp_s) · b_s`. -/
def newtonWitB (q F R S M A z w0 u0 a0 b0 s : PTm n) :=
  fstT (sndT (newtonCert q F R S M A z w0 u0 a0 b0 s))
omit [Coefficients] in
ipra_subst newtonWitB [subst_newtonCert]

/-- Lift-difference witness `c_s` with `w_s = w_0 + z · c_s`. -/
def newtonWitC (q F R S M A z w0 u0 a0 b0 s : PTm n) :=
  fstT (sndT (sndT (newtonCert q F R S M A z w0 u0 a0 b0 s)))
omit [Coefficients] in
ipra_subst newtonWitC [subst_newtonCert]

/-- Scaling cofactor `zp_s` with `z · zp_s = z^{2^s}`. -/
def newtonWitZp (q F R S M A z w0 u0 a0 b0 s : PTm n) :=
  sndT (sndT (sndT (newtonCert q F R S M A z w0 u0 a0 b0 s)))
omit [Coefficients] in
ipra_subst newtonWitZp [subst_newtonCert]

private theorem newtonCert_zero (q F R S M A z w0 u0 a0 b0 : PTm n) :
    Γ ⊢[PRAAx] newtonCert q F R S M A z w0 u0 a0 b0 zero ≐
      pairT a0 (pairT b0 (pairT (coeffZero q F) (coeffUnit q F R S))) := by
  refine (rec2_zero certStart certStep _).eqTrans ?_
  change Γ ⊢[PRAAx] inst1 certStart (certData q F R S M A z w0 u0 a0 b0) ≐ _
  ipra_eval [inst1, certStart, certData]

private theorem newtonCert_succ (q F R S M A z w0 u0 a0 b0 s : PTm n) :
    let ws := newtonRoot q F R S M A w0 u0 s
    let us := newtonInv q F R S M A w0 u0 s
    let a := newtonWitA q F R S M A z w0 u0 a0 b0 s
    let b := newtonWitB q F R S M A z w0 u0 a0 b0 s
    let c := newtonWitC q F R S M A z w0 u0 a0 b0 s
    let zp := newtonWitZp q F R S M A z w0 u0 a0 b0 s
    let zk := coeffMul q F R S z zp
    let h := coeffNeg q F (coeffMul q F R S us (packedEval q F R S ws M A))
    let Q := packedTaylorQuot q F R S ws h M A
    let D := packedDerivFirstQuot q F R S ws h M A
    let e := coeffAdd q F b (coeffMul q F R S (coeffMul q F R S us a) (coeffMul q F R S D us))
    let a1 := coeffAdd q F (coeffMul q F R S b a)
      (coeffMul q F R S (coeffMul q F R S (coeffMul q F R S us a) (coeffMul q F R S us a)) Q)
    let b1 := coeffMul q F R S e e
    let c1 := coeffAdd q F c (coeffMul q F R S zp (coeffNeg q F (coeffMul q F R S us a)))
    let zp1 := coeffMul q F R S zp zk
    Γ ⊢[PRAAx] newtonCert q F R S M A z w0 u0 a0 b0 (succ s) ≐
      pairT a1 (pairT b1 (pairT c1 zp1)) := by
  refine (rec2_succ certStart certStep s _).eqTrans ?_
  change Γ ⊢[PRAAx] inst3 certStep s (newtonCert q F R S M A z w0 u0 a0 b0 s)
    (certData q F R S M A z w0 u0 a0 b0) ≐ _
  ipra_eval [certStep, certData, newtonData, subst_coeffAdd, subst_coeffMul, subst_coeffNeg,
    subst_packedEval, subst_packedTaylorQuot, subst_packedDerivFirstQuot, subst_newtonRoot,
    subst_newtonInv]

theorem newtonWitA_zero (q F R S M A z w0 u0 a0 b0 : PTm n) :
    Γ ⊢[PRAAx] newtonWitA q F R S M A z w0 u0 a0 b0 zero ≐ a0 :=
  (congrFst (newtonCert_zero q F R S M A z w0 u0 a0 b0)).eqTrans (fst_pair _ _)

theorem newtonWitB_zero (q F R S M A z w0 u0 a0 b0 : PTm n) :
    Γ ⊢[PRAAx] newtonWitB q F R S M A z w0 u0 a0 b0 zero ≐ b0 :=
  (congrFst (congrSnd (newtonCert_zero q F R S M A z w0 u0 a0 b0))).eqTrans
    ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))

theorem newtonWitC_zero (q F R S M A z w0 u0 a0 b0 : PTm n) :
    Γ ⊢[PRAAx] newtonWitC q F R S M A z w0 u0 a0 b0 zero ≐ coeffZero q F :=
  (congrFst (congrSnd (congrSnd (newtonCert_zero q F R S M A z w0 u0 a0 b0)))).eqTrans
    ((congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))

theorem newtonWitZp_zero (q F R S M A z w0 u0 a0 b0 : PTm n) :
    Γ ⊢[PRAAx] newtonWitZp q F R S M A z w0 u0 a0 b0 zero ≐ coeffUnit q F R S :=
  (congrSnd (congrSnd (congrSnd (newtonCert_zero q F R S M A z w0 u0 a0 b0)))).eqTrans
    ((congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))

theorem newtonWitA_succ (q F R S M A z w0 u0 a0 b0 s : PTm n) :
    let ws := newtonRoot q F R S M A w0 u0 s
    let us := newtonInv q F R S M A w0 u0 s
    let a := newtonWitA q F R S M A z w0 u0 a0 b0 s
    let b := newtonWitB q F R S M A z w0 u0 a0 b0 s
    let h := coeffNeg q F (coeffMul q F R S us (packedEval q F R S ws M A))
    let Q := packedTaylorQuot q F R S ws h M A
    Γ ⊢[PRAAx] newtonWitA q F R S M A z w0 u0 a0 b0 (succ s) ≐
      coeffAdd q F (coeffMul q F R S b a)
        (coeffMul q F R S (coeffMul q F R S (coeffMul q F R S us a) (coeffMul q F R S us a)) Q) :=
  (congrFst (newtonCert_succ q F R S M A z w0 u0 a0 b0 s)).eqTrans (fst_pair _ _)

theorem newtonWitB_succ (q F R S M A z w0 u0 a0 b0 s : PTm n) :
    let ws := newtonRoot q F R S M A w0 u0 s
    let us := newtonInv q F R S M A w0 u0 s
    let a := newtonWitA q F R S M A z w0 u0 a0 b0 s
    let b := newtonWitB q F R S M A z w0 u0 a0 b0 s
    let h := coeffNeg q F (coeffMul q F R S us (packedEval q F R S ws M A))
    let D := packedDerivFirstQuot q F R S ws h M A
    let e := coeffAdd q F b (coeffMul q F R S (coeffMul q F R S us a) (coeffMul q F R S D us))
    Γ ⊢[PRAAx] newtonWitB q F R S M A z w0 u0 a0 b0 (succ s) ≐ coeffMul q F R S e e :=
  (congrFst (congrSnd (newtonCert_succ q F R S M A z w0 u0 a0 b0 s))).eqTrans
    ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _))

theorem newtonWitC_succ (q F R S M A z w0 u0 a0 b0 s : PTm n) :
    let us := newtonInv q F R S M A w0 u0 s
    let a := newtonWitA q F R S M A z w0 u0 a0 b0 s
    let c := newtonWitC q F R S M A z w0 u0 a0 b0 s
    let zp := newtonWitZp q F R S M A z w0 u0 a0 b0 s
    Γ ⊢[PRAAx] newtonWitC q F R S M A z w0 u0 a0 b0 (succ s) ≐
      coeffAdd q F c (coeffMul q F R S zp (coeffNeg q F (coeffMul q F R S us a))) :=
  (congrFst (congrSnd (congrSnd (newtonCert_succ q F R S M A z w0 u0 a0 b0 s)))).eqTrans
    ((congrFst (congrSnd (snd_pair _ _))).eqTrans ((congrFst (snd_pair _ _)).eqTrans (fst_pair _ _)))

theorem newtonWitZp_succ (q F R S M A z w0 u0 a0 b0 s : PTm n) :
    let zp := newtonWitZp q F R S M A z w0 u0 a0 b0 s
    Γ ⊢[PRAAx] newtonWitZp q F R S M A z w0 u0 a0 b0 (succ s) ≐
      coeffMul q F R S zp (coeffMul q F R S z zp) :=
  (congrSnd (congrSnd (congrSnd (newtonCert_succ q F R S M A z w0 u0 a0 b0 s)))).eqTrans
    ((congrSnd (congrSnd (snd_pair _ _))).eqTrans ((congrSnd (snd_pair _ _)).eqTrans (snd_pair _ _)))

/-- Quantifier-free quadratic Newton invariant formula at step `s`, using explicit PR witnesses
`(newtonWitA, newtonWitB, newtonWitC, newtonWitZp)`. -/
def henselInvFm (q F R S M A z w0 u0 a0 b0 s : PTm n) : Fm PTm n :=
  let ws := newtonRoot q F R S M A w0 u0 s
  let us := newtonInv q F R S M A w0 u0 s
  let a := newtonWitA q F R S M A z w0 u0 a0 b0 s
  let b := newtonWitB q F R S M A z w0 u0 a0 b0 s
  let c := newtonWitC q F R S M A z w0 u0 a0 b0 s
  let zp := newtonWitZp q F R S M A z w0 u0 a0 b0 s
  let zk := coeffMul q F R S z zp
  coeffScale q F one ws ≐ ws ⋏
  coeffScale q F one us ≐ us ⋏
  packedEval q F R S ws M A ≐ coeffMul q F R S zk a ⋏
  coeffSub q F (coeffUnit q F R S)
    (coeffMul q F R S (packedDeriv q F R S ws M A) us) ≐ coeffMul q F R S zk b ⋏
  ws ≐ coeffAdd q F w0 (coeffMul q F R S z c) ⋏
  zk ≐ coeffPower q F R S z (pw two s)

theorem subst_henselInvFm {m : ℕ} (σ : Fin n → PTm m) (q F R S M A z w0 u0 a0 b0 s : PTm n) :
    Fm.subst (henselInvFm q F R S M A z w0 u0 a0 b0 s) σ =
      henselInvFm (Syn.subst σ q) (Syn.subst σ F) (Syn.subst σ R) (Syn.subst σ S)
        (Syn.subst σ M) (Syn.subst σ A) (Syn.subst σ z) (Syn.subst σ w0) (Syn.subst σ u0)
        (Syn.subst σ a0) (Syn.subst σ b0) (Syn.subst σ s) := by
  simp only [henselInvFm, Fm.subst_and, Fm.subst_eq, subst_coeffScale, subst_newtonRoot,
    subst_newtonInv, subst_newtonWitA, subst_newtonWitB, subst_newtonWitC, subst_newtonWitZp,
    subst_coeffPower, subst_packedEval, subst_packedDeriv, subst_coeffMul, subst_coeffSub,
    subst_coeffUnit, subst_coeffAdd, pw, subst_ap2, ConciseIPRA.PTm.subst_zero,
    ConciseIPRA.PTm.subst_succ]

theorem henselInvFm_QF (q F R S M A z w0 u0 a0 b0 s : PTm n) :
    (henselInvFm q F R S M A z w0 u0 a0 b0 s).QF := by
  simp [henselInvFm, Fm.QF]

/-- Quadratic invariant across all Newton iterations `s`. -/
theorem hensel_newton_invariant [ModularCoefficients] [UnitalCoefficients]
    (q F R S M A z w0 u0 a0 b0 s : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hw0 : Γ ⊢[PRAAx] coeffScale q F one w0 ≐ w0)
    (hu0 : Γ ⊢[PRAAx] coeffScale q F one u0 ≐ u0)
    (hf0 : Γ ⊢[PRAAx] packedEval q F R S w0 M A ≐ coeffMul q F R S z a0)
    (hinv0 : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (packedDeriv q F R S w0 M A) u0) ≐ coeffMul q F R S z b0) :
    Γ ⊢[PRAAx] henselInvFm q F R S M A z w0 u0 a0 b0 s := by
  have pos := le_trans Common.one_le_two hq
  ipra_induct s using [subst_henselInvFm, henselInvFm_QF]
  · have hwz := newtonRoot_zero (Γ := Γ) q F R S M A w0 u0
    have huz := newtonInv_zero (Γ := Γ) q F R S M A w0 u0
    have haz := newtonWitA_zero (Γ := Γ) q F R S M A z w0 u0 a0 b0
    have hbz := newtonWitB_zero (Γ := Γ) q F R S M A z w0 u0 a0 b0
    have hcz := newtonWitC_zero (Γ := Γ) q F R S M A z w0 u0 a0 b0
    have hzpz := newtonWitZp_zero (Γ := Γ) q F R S M A z w0 u0 a0 b0
    have hzk0 : Γ ⊢[PRAAx] coeffMul q F R S z (newtonWitZp q F R S M A z w0 u0 a0 b0 zero) ≐ z :=
      (mul_pair_congr q F R S (.eqRefl z) hzpz).eqTrans (coeff_mul_unit_of_red q F R S z hq hF hR hz)
    have hzpow0 : Γ ⊢[PRAAx] coeffPower q F R S z (pw two zero) ≐ z :=
      (coeff_power_congr q F R S (.eqRefl z) (pw_zero two)).eqTrans
        (coeff_power_one_of_red q F R S z hq hF hR hz)
    refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ ?_))))
    · exact (scalar_right_congr q F one hwz).eqTrans (hw0.eqTrans hwz.eqSymm)
    · exact (scalar_right_congr q F one huz).eqTrans (hu0.eqTrans huz.eqSymm)
    · exact (packed_eval_congr q F R S hwz (.eqRefl _) (.eqRefl _)).eqTrans
        (hf0.eqTrans (mul_pair_congr q F R S hzk0.eqSymm haz.eqSymm))
    · exact (coeffSub_congr q F (.eqRefl _)
          (mul_pair_congr q F R S (packed_deriv_congr q F R S hwz (.eqRefl _) (.eqRefl _)) huz)).eqTrans
        (hinv0.eqTrans (mul_pair_congr q F R S hzk0.eqSymm hbz.eqSymm))
    · exact hwz.eqTrans ((coeff_add_zero_of_red q F w0 pos hw0).eqSymm.eqTrans
        (sum_congr q F (.eqRefl w0) ((empty_product q F R S z).eqSymm.eqTrans
          (mul_pair_congr q F R S (.eqRefl z) hcz.eqSymm))))
    · exact hzk0.eqTrans hzpow0.eqSymm
  · ipra_step [ih] with [hq, hF, hR, pos, hz] using [subst_henselInvFm]
    ipra_scope k sh Δ shifting [q, F, R, S, M, A, z, w0, u0, a0, b0]
    unfold henselInvFm at ih
    have hws_red : Δ ⊢[PRAAx] coeffScale q' F' one (newtonRoot q' F' R' S' M' A' w0' u0' k) ≐
        newtonRoot q' F' R' S' M' A' w0' u0' k := ih.andE₁
    have hfa := ih.andE₂.andE₂.andE₁
    have hinvb := ih.andE₂.andE₂.andE₂.andE₁
    have hwc := ih.andE₂.andE₂.andE₂.andE₂.andE₁
    have hzkp := ih.andE₂.andE₂.andE₂.andE₂.andE₂
    let ws := newtonRoot q' F' R' S' M' A' w0' u0' k
    let us := newtonInv q' F' R' S' M' A' w0' u0' k
    let a := newtonWitA q' F' R' S' M' A' z' w0' u0' a0' b0' k
    let b := newtonWitB q' F' R' S' M' A' z' w0' u0' a0' b0' k
    let c := newtonWitC q' F' R' S' M' A' z' w0' u0' a0' b0' k
    let zp := newtonWitZp q' F' R' S' M' A' z' w0' u0' a0' b0' k
    let ws1 := newtonRoot q' F' R' S' M' A' w0' u0' (succ k)
    let us1 := newtonInv q' F' R' S' M' A' w0' u0' (succ k)
    let a1 := newtonWitA q' F' R' S' M' A' z' w0' u0' a0' b0' (succ k)
    let b1 := newtonWitB q' F' R' S' M' A' z' w0' u0' a0' b0' (succ k)
    let c1 := newtonWitC q' F' R' S' M' A' z' w0' u0' a0' b0' (succ k)
    let zp1 := newtonWitZp q' F' R' S' M' A' z' w0' u0' a0' b0' (succ k)
    let mul := coeffMul q' F' R' S'
    let zk := mul z' zp
    let zk1 := mul z' zp1
    let wNext := newtonNextRoot q' F' R' S' M' A' ws us
    let uNext := newtonNextInv q' F' R' S' M' A' ws us
    have hw_succ : Δ ⊢[PRAAx] ws1 ≐ wNext := newtonRoot_succ q' F' R' S' M' A' w0' u0' k
    have hu_succ : Δ ⊢[PRAAx] us1 ≐ uNext := newtonInv_succ q' F' R' S' M' A' w0' u0' k
    have ha_succ := newtonWitA_succ (Γ := Δ) q' F' R' S' M' A' z' w0' u0' a0' b0' k
    have hb_succ := newtonWitB_succ (Γ := Δ) q' F' R' S' M' A' z' w0' u0' a0' b0' k
    have hc_succ := newtonWitC_succ (Γ := Δ) q' F' R' S' M' A' z' w0' u0' a0' b0' k
    have hzp_succ := newtonWitZp_succ (Γ := Δ) q' F' R' S' M' A' z' w0' u0' a0' b0' k
    have hstep := newton_step_quadratic (Γ := Δ) q' F' R' S' M' A' ws us zk a b hq hF hR hws_red hfa hinvb
    have hzk_sq : Δ ⊢[PRAAx] mul zk zk ≐ zk1 :=
      (coeff_mul_assoc q' F' R' S' z' zp zk hq hF hR).eqTrans
        (mul_pair_congr q' F' R' S' (.eqRefl z') hzp_succ.eqSymm)
    have hpow2 : Δ ⊢[PRAAx] pw two k + pw two k ≐ pw two (succ k) :=
      (by ipra_ring : Δ ⊢[PRAAx] pw two k + pw two k ≐ pw two k * two).eqTrans (pw_succ two k).eqSymm
    have hzk1_pow : Δ ⊢[PRAAx] zk1 ≐ coeffPower q' F' R' S' z' (pw two (succ k)) :=
      hzk_sq.eqSymm.eqTrans ((mul_pair_congr q' F' R' S' hzkp hzkp).eqTrans
        ((coeff_power_add q' F' R' S' z' (pw two k) (pw two k) hq hF hR).eqSymm.eqTrans
          (coeff_power_congr q' F' R' S' (.eqRefl z') hpow2)))
    refine .andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ (.andI ?_ hzk1_pow))))
    · exact (scalar_right_congr q' F' one hw_succ).eqTrans (hstep.andE₁.eqTrans hw_succ.eqSymm)
    · exact (scalar_right_congr q' F' one hu_succ).eqTrans (hstep.andE₂.andE₁.eqTrans hu_succ.eqSymm)
    · exact (packed_eval_congr q' F' R' S' hw_succ (.eqRefl _) (.eqRefl _)).eqTrans
        (hstep.andE₂.andE₂.andE₂.andE₁.eqTrans (mul_pair_congr q' F' R' S' hzk_sq ha_succ.eqSymm))
    · exact (coeffSub_congr q' F' (.eqRefl _)
          (mul_pair_congr q' F' R' S' (packed_deriv_congr q' F' R' S' hw_succ (.eqRefl _) (.eqRefl _))
            hu_succ)).eqTrans
        (hstep.andE₂.andE₂.andE₂.andE₂.eqTrans (mul_pair_congr q' F' R' S' hzk_sq hb_succ.eqSymm))
    · let d := coeffNeg q' F' (mul us a)
      refine hw_succ.eqTrans (hstep.andE₂.andE₂.andE₁.eqTrans ?_)
      refine (sum_congr q' F' hwc (.eqRefl (mul zk d))).eqTrans ?_
      refine (add_assoc_vec q' F' w0' (mul z' c) (mul (mul z' zp) d) pos).eqTrans ?_
      refine sum_congr q' F' (.eqRefl w0') ?_
      refine (sum_congr q' F' (.eqRefl _) (coeff_mul_assoc q' F' R' S' z' zp d hq hF hR)).eqTrans ?_
      exact (mul_add_vec q' F' R' S' z' c (mul zp d) pos).eqSymm.eqTrans
        (mul_pair_congr q' F' R' S' (.eqRefl z') hc_succ.eqSymm)

/-- Constructive exact Hensel root lift modulo any nilpotent ideal `(z)` with `z^K = 0`:
returns reduced root `W := newtonRoot ... K`, reduced inverse `U := newtonInv ... K`,
`f(W) = 0`, `f'(W) · U = 1`, and explicit witness `C := newtonWitC ... K` with `W = w0 + z · C`. -/
theorem hensel_exact_root [ModularCoefficients] [UnitalCoefficients]
    (q F R S M A z K w0 u0 a0 b0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hw0 : Γ ⊢[PRAAx] coeffScale q F one w0 ≐ w0)
    (hu0 : Γ ⊢[PRAAx] coeffScale q F one u0 ≐ u0)
    (hf0 : Γ ⊢[PRAAx] packedEval q F R S w0 M A ≐ coeffMul q F R S z a0)
    (hinv0 : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (packedDeriv q F R S w0 M A) u0) ≐ coeffMul q F R S z b0) :
    let W := newtonRoot q F R S M A w0 u0 K
    let U := newtonInv q F R S M A w0 u0 K
    let C := newtonWitC q F R S M A z w0 u0 a0 b0 K
    Γ ⊢[PRAAx] coeffScale q F one W ≐ W ⋏
      coeffScale q F one U ≐ U ⋏
      packedEval q F R S W M A ≐ coeffZero q F ⋏
      coeffMul q F R S (packedDeriv q F R S W M A) U ≐ coeffUnit q F R S ⋏
      W ≐ coeffAdd q F w0 (coeffMul q F R S z C) := by
  intro W U C
  have pos := le_trans Common.one_le_two hq
  have hinv := hensel_newton_invariant q F R S M A z w0 u0 a0 b0 K hq hF hR hz hw0 hu0 hf0 hinv0
  unfold henselInvFm at hinv
  have hW_red := hinv.andE₁
  have hU_red := hinv.andE₂.andE₁
  have hfa := hinv.andE₂.andE₂.andE₁
  have hinvb := hinv.andE₂.andE₂.andE₂.andE₁
  have hwc := hinv.andE₂.andE₂.andE₂.andE₂.andE₁
  have hzkp := hinv.andE₂.andE₂.andE₂.andE₂.andE₂
  have hzpow : Γ ⊢[PRAAx] coeffPower q F R S z (pw two K) ≐ coeffZero q F :=
    coeff_power_zero_of_le q F R S z K (pw two K) hq hF hR hzK (le_pw_two K)
  have hzk0 : Γ ⊢[PRAAx] coeffMul q F R S z (newtonWitZp q F R S M A z w0 u0 a0 b0 K) ≐ coeffZero q F :=
    hzkp.eqTrans hzpow
  have hfW : Γ ⊢[PRAAx] packedEval q F R S W M A ≐ coeffZero q F :=
    hfa.eqTrans ((mul_pair_congr q F R S hzk0 (.eqRefl _)).eqTrans (empty_left_product q F R S _))
  have hSub0 : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (packedDeriv q F R S W M A) U) ≐ coeffZero q F :=
    hinvb.eqTrans ((mul_pair_congr q F R S hzk0 (.eqRefl _)).eqTrans (empty_left_product q F R S _))
  have hDerivU : Γ ⊢[PRAAx] coeffMul q F R S (packedDeriv q F R S W M A) U ≐ coeffUnit q F R S :=
    (coeff_eq_of_sub_zero_of_red q F (coeffUnit q F R S)
      (coeffMul q F R S (packedDeriv q F R S W M A) U) pos
      (coeff_unit_one q F R S hq hF hR) (one_product q F R S _ _ pos) hSub0).eqSymm
  exact .andI hW_red (.andI hU_red (.andI hfW (.andI hDerivU hwc)))

/-- Uniqueness of reduced roots of a packed polynomial when `v - w ∈ (z)` and `f'(w)` is invertible
modulo `(z)`, with `z^K = 0`. -/
theorem hensel_root_unique_at [ModularCoefficients] [UnitalCoefficients]
    (q F R S M A z K v w u d b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hv : Γ ⊢[PRAAx] coeffScale q F one v ≐ v)
    (hw : Γ ⊢[PRAAx] coeffScale q F one w ≐ w)
    (hfv : Γ ⊢[PRAAx] packedEval q F R S v M A ≐ coeffZero q F)
    (hfw : Γ ⊢[PRAAx] packedEval q F R S w M A ≐ coeffZero q F)
    (hdiff : Γ ⊢[PRAAx] coeffSub q F v w ≐ coeffMul q F R S z d)
    (hinv : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (packedDeriv q F R S w M A) u) ≐ coeffMul q F R S z b) :
    Γ ⊢[PRAAx] v ≐ w := by
  have pos := le_trans Common.one_le_two hq
  let mul := coeffMul q F R S
  let unit := coeffUnit q F R S
  let h := coeffSub q F v w
  let df := packedDeriv q F R S w M A
  let Q := packedTaylorQuot q F R S w h M A
  have hh_red : Γ ⊢[PRAAx] coeffScale q F one h ≐ h := coeff_sub_red q F v w pos hv
  have hunit_red : Γ ⊢[PRAAx] coeffScale q F one unit ≐ unit := coeff_unit_one q F R S hq hF hR
  have hwh : Γ ⊢[PRAAx] coeffAdd q F w h ≐ v :=
    (add_comm_vec q F w h).eqTrans (coeff_sub_add_cancel_of_red q F v w pos hv hw)
  have hf_add : Γ ⊢[PRAAx] coeffAdd q F (coeffAdd q F (packedEval q F R S w M A) (mul df h)) (mul (mul h h) Q) ≐
      coeffZero q F :=
    (packed_eval_taylor q F R S w h M A hq hF hR).eqSymm.eqTrans
      ((packed_eval_congr q F R S hwh (.eqRefl _) (.eqRefl _)).eqTrans hfv)
  have hquad0 : Γ ⊢[PRAAx] coeffAdd q F (mul df h) (mul (mul h h) Q) ≐ coeffZero q F :=
    (sum_congr q F (coeff_zero_add_of_red q F (mul df h) pos (one_product q F R S df h pos)).eqSymm (.eqRefl _)).eqTrans
      ((sum_congr q F (sum_congr q F hfw.eqSymm (.eqRefl _)) (.eqRefl _)).eqTrans hf_add)
  have hu_quad0 : Γ ⊢[PRAAx] coeffAdd q F (mul u (mul df h)) (mul u (mul (mul h h) Q)) ≐ coeffZero q F :=
    (mul_add_vec q F R S u (mul df h) (mul (mul h h) Q) pos).eqSymm.eqTrans
      ((mul_pair_congr q F R S (.eqRefl u) hquad0).eqTrans
        ((coeff_mul_comm q F R S u (coeffZero q F) pos hF).eqTrans (empty_left_product q F R S u)))
  have hdfu_eq : Γ ⊢[PRAAx] mul df u ≐ coeffSub q F unit (mul z b) := by
    have p1 : Γ ⊢[PRAAx] coeffSub q F unit (coeffSub q F unit (mul df u)) ≐ mul df u := by
      refine (sum_congr q F (.eqRefl _) (coeff_neg_add q F unit (coeffNeg q F (mul df u)) pos)).eqTrans ?_
      refine (add_assoc_vec q F unit (coeffNeg q F unit) (coeffNeg q F (coeffNeg q F (mul df u))) pos).eqSymm.eqTrans ?_
      refine (sum_congr q F (coeff_add_inverse q F unit pos hunit_red)
        (coeff_neg_neg_of_red q F (mul df u) pos (one_product q F R S df u pos))).eqTrans ?_
      exact coeff_zero_add_of_red q F (mul df u) pos (one_product q F R S df u pos)
    exact p1.eqSymm.eqTrans (coeffSub_congr q F (.eqRefl _) hinv)
  have hterm1 : Γ ⊢[PRAAx] mul u (mul df h) ≐ coeffSub q F h (mul (mul z b) h) := by
    refine (coeff_mul_assoc q F R S u df h hq hF hR).eqSymm.eqTrans ?_
    refine (mul_pair_congr q F R S ((coeff_mul_comm q F R S u df pos hF).eqTrans hdfu_eq) (.eqRefl h)).eqTrans ?_
    exact (coeff_mul_sub_left q F R S unit (mul z b) h pos).eqTrans
      (coeffSub_congr q F (coeff_unit_mul_of_red q F R S h hq hF hR hh_red) (.eqRefl _))
  let P := mul d (mul u Q)
  have hterm2 : Γ ⊢[PRAAx] mul u (mul (mul h h) Q) ≐ mul (mul z P) h := by
    refine (coeff_mul_assoc q F R S u (mul h h) Q hq hF hR).eqSymm.eqTrans ?_
    refine (coeff_mul_comm q F R S (mul u (mul h h)) Q pos hF).eqTrans ?_
    refine (coeff_mul_assoc q F R S Q u (mul h h) hq hF hR).eqSymm.eqTrans ?_
    refine (mul_pair_congr q F R S (coeff_mul_comm q F R S Q u pos hF) (.eqRefl _)).eqTrans ?_
    refine (coeff_mul_assoc q F R S (mul u Q) h h hq hF hR).eqSymm.eqTrans ?_
    refine mul_pair_congr q F R S ?_ (.eqRefl h)
    refine (coeff_mul_comm q F R S (mul u Q) h pos hF).eqTrans ?_
    exact (mul_pair_congr q F R S hdiff (.eqRefl (mul u Q))).eqTrans
      (coeff_mul_assoc q F R S z d (mul u Q) hq hF hR)
  let E := coeffSub q F b P
  let N := mul z E
  have hsub_Nh : Γ ⊢[PRAAx] coeffSub q F h (mul N h) ≐ coeffZero q F := by
    have hc1 : Γ ⊢[PRAAx] coeffAdd q F (coeffNeg q F (mul (mul z b) h)) (mul (mul z P) h) ≐
        coeffNeg q F (mul N h) := by
      refine (sum_congr q F (.eqRefl _)
          (coeff_neg_neg_of_red q F (mul (mul z P) h) pos (one_product q F R S _ _ pos)).eqSymm).eqTrans ?_
      refine (coeff_neg_add q F (mul (mul z b) h) (coeffNeg q F (mul (mul z P) h)) pos).eqSymm.eqTrans ?_
      refine coeffNeg_congr q F ?_
      exact (coeff_mul_sub_left q F R S (mul z b) (mul z P) h pos).eqSymm.eqTrans
        (mul_pair_congr q F R S (coeff_mul_sub_right q F R S z b P pos hF).eqSymm (.eqRefl h))
    have hc0 : Γ ⊢[PRAAx] coeffAdd q F (coeffSub q F h (mul (mul z b) h)) (mul (mul z P) h) ≐ coeffZero q F :=
      (sum_congr q F hterm1 hterm2).eqSymm.eqTrans hu_quad0
    exact (sum_congr q F (.eqRefl h) hc1).eqSymm.eqTrans
      ((add_assoc_vec q F h (coeffNeg q F (mul (mul z b) h)) (mul (mul z P) h) pos).eqSymm.eqTrans hc0)
  have h1N_h : Γ ⊢[PRAAx] mul (coeffSub q F unit N) h ≐ coeffZero q F :=
    (coeff_mul_sub_left q F R S unit N h pos).eqTrans
      ((coeffSub_congr q F (coeff_unit_mul_of_red q F R S h hq hF hR hh_red) (.eqRefl _)).eqTrans hsub_Nh)
  have hNK : Γ ⊢[PRAAx] coeffPower q F R S N K ≐ coeffZero q F := by
    refine coeff_power_factor_zero q F R S z E N one K K hq hF hR hzK ?_ ?_
    · exact (one_product q F R S z E pos).eqTrans
        (mul_pair_congr q F R S (coeff_power_one_of_red q F R S z hq hF hR hz).eqSymm (.eqRefl E))
    · exact le_congr (.eqRefl _) (one_mul K).eqSymm (le_refl K)
  let G := geometric q F R S N K
  have hgi := geometric_inverse q F R S N K pos hF hNK
  have hG_red : Γ ⊢[PRAAx] coeffScale q F one G ≐ G :=
    (scalar_right_congr q F one hgi.eqSymm).eqTrans
      ((coeff_scale_one_add q F unit (mul N G) pos hunit_red (one_product q F R S N G pos)).eqTrans hgi)
  have hinv_id : Γ ⊢[PRAAx] mul (coeffSub q F unit N) G ≐ unit := by
    refine (coeff_mul_sub_left q F R S unit N G pos).eqTrans ?_
    refine (coeffSub_congr q F (coeff_unit_mul_of_red q F R S G hq hF hR hG_red) (.eqRefl _)).eqTrans ?_
    refine (coeffSub_congr q F hgi.eqSymm (.eqRefl _)).eqTrans ?_
    exact coeff_add_sub_cancel_of_red q F unit (mul N G) pos hunit_red (one_product q F R S N G pos)
  have hh0 : Γ ⊢[PRAAx] h ≐ coeffZero q F := by
    refine (coeff_unit_mul_of_red q F R S h hq hF hR hh_red).eqSymm.eqTrans ?_
    refine (mul_pair_congr q F R S hinv_id.eqSymm (.eqRefl h)).eqTrans ?_
    refine (coeff_mul_assoc q F R S (coeffSub q F unit N) G h hq hF hR).eqTrans ?_
    refine (mul_pair_congr q F R S (.eqRefl _) (coeff_mul_comm q F R S G h pos hF)).eqTrans ?_
    refine (coeff_mul_assoc q F R S (coeffSub q F unit N) h G hq hF hR).eqSymm.eqTrans ?_
    exact (mul_pair_congr q F R S h1N_h (.eqRefl G)).eqTrans (empty_left_product q F R S G)
  exact coeff_eq_of_sub_zero_of_red q F v w pos hv hw hh0

/-- Uniqueness of Hensel lifts sharing the same base point `(w0, u0)` modulo `(z)` with `z^K = 0`. -/
theorem hensel_root_unique [ModularCoefficients] [UnitalCoefficients]
    (q F R S M A z K w0 u0 b0 c1 c2 v w : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z)
    (hzK : Γ ⊢[PRAAx] coeffPower q F R S z K ≐ coeffZero q F)
    (hw0_red : Γ ⊢[PRAAx] coeffScale q F one w0 ≐ w0)
    (hv : Γ ⊢[PRAAx] coeffScale q F one v ≐ v)
    (hw : Γ ⊢[PRAAx] coeffScale q F one w ≐ w)
    (hfv : Γ ⊢[PRAAx] packedEval q F R S v M A ≐ coeffZero q F)
    (hfw : Γ ⊢[PRAAx] packedEval q F R S w M A ≐ coeffZero q F)
    (hv0 : Γ ⊢[PRAAx] v ≐ coeffAdd q F w0 (coeffMul q F R S z c1))
    (hw0 : Γ ⊢[PRAAx] w ≐ coeffAdd q F w0 (coeffMul q F R S z c2))
    (hinv0 : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (packedDeriv q F R S w0 M A) u0) ≐ coeffMul q F R S z b0) :
    Γ ⊢[PRAAx] v ≐ w := by
  have pos := le_trans Common.one_le_two hq
  let mul := coeffMul q F R S
  have hdiff : Γ ⊢[PRAAx] coeffSub q F v w ≐ mul z (coeffSub q F c1 c2) := by
    refine (coeffSub_congr q F hv0 hw0).eqTrans ?_
    refine (sum_congr q F (.eqRefl _) (coeff_neg_add q F w0 (mul z c2) pos)).eqTrans ?_
    refine (add_assoc_vec q F (coeffAdd q F w0 (mul z c1)) (coeffNeg q F w0) (coeffNeg q F (mul z c2)) pos).eqSymm.eqTrans ?_
    have hc1 : Γ ⊢[PRAAx] coeffAdd q F (coeffAdd q F w0 (mul z c1)) (coeffNeg q F w0) ≐ mul z c1 := by
      refine (add_assoc_vec q F w0 (mul z c1) (coeffNeg q F w0) pos).eqTrans ?_
      refine (sum_congr q F (.eqRefl w0) (add_comm_vec q F (mul z c1) (coeffNeg q F w0))).eqTrans ?_
      refine (add_assoc_vec q F w0 (coeffNeg q F w0) (mul z c1) pos).eqSymm.eqTrans ?_
      exact (sum_congr q F (coeff_add_inverse q F w0 pos hw0_red) (.eqRefl _)).eqTrans
        (coeff_zero_add_of_red q F (mul z c1) pos (one_product q F R S z c1 pos))
    exact (sum_congr q F hc1 (.eqRefl _)).eqTrans (coeff_mul_sub_right q F R S z c1 c2 pos hF).eqSymm
  let D2 := packedDerivFirstQuot q F R S w0 (mul z c2) M A
  have hderiv : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S) (mul (packedDeriv q F R S w M A) u0) ≐
      mul z (coeffSub q F b0 (mul c2 (mul D2 u0))) := by
    have hdx : Γ ⊢[PRAAx] mul (packedDeriv q F R S w M A) u0 ≐
        coeffAdd q F (mul (packedDeriv q F R S w0 M A) u0) (mul z (mul c2 (mul D2 u0))) := by
      refine (mul_pair_congr q F R S
        ((packed_deriv_congr q F R S hw0 (.eqRefl _) (.eqRefl _)).eqTrans
          (packed_deriv_add_first q F R S w0 (mul z c2) M A hq hF hR)) (.eqRefl u0)).eqTrans ?_
      refine (add_mul_vec q F R S (packedDeriv q F R S w0 M A) (mul (mul z c2) D2) u0 pos).eqTrans ?_
      refine sum_congr q F (.eqRefl _) ?_
      exact (coeff_mul_assoc q F R S (mul z c2) D2 u0 hq hF hR).eqTrans
        (coeff_mul_assoc q F R S z c2 (mul D2 u0) hq hF hR)
    refine (coeffSub_congr q F (.eqRefl _) hdx).eqTrans ?_
    refine (sum_congr q F (.eqRefl _) (coeff_neg_add q F _ _ pos)).eqTrans ?_
    refine (add_assoc_vec q F (coeffUnit q F R S) _ _ pos).eqSymm.eqTrans ?_
    exact (sum_congr q F hinv0 (coeff_mul_neg_right q F R S z (mul c2 (mul D2 u0)) pos hF).eqSymm).eqTrans
      (mul_add_vec q F R S z b0 (coeffNeg q F (mul c2 (mul D2 u0))) pos).eqSymm
  exact hensel_root_unique_at q F R S M A z K v w u0 (coeffSub q F c1 c2)
    (coeffSub q F b0 (mul c2 (mul D2 u0))) hq hF hR hz hzK hv hw hfv hfw hdiff hderiv

end HenselLifting

/-! ## Section 4: Monic Power Identity, `p`-adic, and Uniformizer Hensel Lifts -/

section PadicAndParameterHensel

variable [Coefficients]

/-- Any root of a monic degree-`F` polynomial `A` evaluated in `(q, J, r, s)` satisfies
`X^F = - Σ_{i<F} A_i · X^i`. -/
theorem packed_eval_monic_power_eq [ModularCoefficients] (q J r s X F A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (hA1 : Γ ⊢[PRAAx] entry A F ≐ one)
    (hroot : Γ ⊢[PRAAx] packedEval q J r s X (succ F) A ≐ coeffZero q J) :
    Γ ⊢[PRAAx] coeffPower q J r s X F ≐ coeffNeg q J (packedEval q J r s X F A) := by
  have pos := le_trans Common.one_le_two hq
  have hPowRed : Γ ⊢[PRAAx] coeffScale q J one (coeffPower q J r s X F) ≐ coeffPower q J r s X F :=
    one_fixes_power q J r s X F hq hJ hr
  have hEvalSplit : Γ ⊢[PRAAx] coeffAdd q J (packedEval q J r s X F A) (coeffPower q J r s X F) ≐
      coeffZero q J := by
    have hsplit : Γ ⊢[PRAAx] packedEval q J r s X (succ F) A ≐
        coeffAdd q J (packedEval q J r s X F A) (coeffScale q J (entry A F) (coeffPower q J r s X F)) :=
      (coeff_sum_succ packedEvalTerm q J F (crossData q J r s X A zero)).eqTrans
        (sum_congr q J (.eqRefl _) (monic_eval_term q J r s X A F))
    refine (sum_congr q J (.eqRefl _) hPowRed.eqSymm).eqTrans ?_
    refine (sum_congr q J (.eqRefl _) ?_).eqTrans (hsplit.eqSymm.eqTrans hroot)
    ipra_rw [hA1] using [subst_coeffScale]
  have hEvalRed : Γ ⊢[PRAAx] coeffScale q J one (packedEval q J r s X F A) ≐ packedEval q J r s X F A :=
    packed_eval_reduced q J r s X F A pos
  refine (coeff_zero_add_of_red q J (coeffPower q J r s X F) pos hPowRed).eqSymm.eqTrans ?_
  refine (sum_congr q J ((add_comm_vec q J (coeffNeg q J (packedEval q J r s X F A))
    (packedEval q J r s X F A)).eqTrans (coeff_add_inverse q J _ pos hEvalRed)).eqSymm (.eqRefl _)).eqTrans ?_
  refine (add_assoc_vec q J (coeffNeg q J (packedEval q J r s X F A))
    (packedEval q J r s X F A) (coeffPower q J r s X F) pos).eqTrans ?_
  exact (sum_congr q J (.eqRefl _) hEvalSplit).eqTrans
    (coeff_add_zero_of_red q J _ pos (coeff_neg_red q J _ pos))

/-- Scalar multiplication by `c` coincides with multiplying by `c • coeffUnit`. -/
theorem coeff_scale_eq_mul_scaled_unit [UnitalCoefficients] (q F R S c A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffScale q F c A ≐
      coeffMul q F R S (coeffScale q F c (coeffUnit q F R S)) A := by
  have pos := le_trans Common.one_le_two hq
  have hc1 : Γ ⊢[PRAAx] coeffScale q F c A ≐ coeffScale q F (c * one) A :=
    coeff_scale_congr_scalar q F A (by ipra_ring)
  refine hc1.eqTrans ((scale_mul q F c one A pos).eqSymm.eqTrans ?_)
  exact (scalar_right_congr q F c (UnitalCoefficients.unit_action q F R S A hq hF hR).eqSymm).eqTrans
    (coeff_scalar_left q F R S c (coeffUnit q F R S) A pos).eqSymm

variable [ModularCoefficients] [UnitalCoefficients]

/-- Constructive `p`-adic Hensel root lifting modulo `p^k` (`p ≥ 2`, `k ≥ 1`), starting from an
approximate root `(w0, u0)` modulo `p`. -/
theorem padic_hensel_exact_root (p k F R S M A w0 u0 a0 b0 : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hw0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one w0 ≐ w0)
    (hu0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one u0 ≐ u0)
    (hf0 : Γ ⊢[PRAAx] packedEval (pw p k) F R S w0 M A ≐ coeffScale (pw p k) F p a0)
    (hinv0 : Γ ⊢[PRAAx] coeffSub (pw p k) F (coeffUnit (pw p k) F R S)
      (coeffMul (pw p k) F R S (packedDeriv (pw p k) F R S w0 M A) u0) ≐ coeffScale (pw p k) F p b0) :
    let q := pw p k
    let z := coeffScale q F p (coeffUnit q F R S)
    let W := newtonRoot q F R S M A w0 u0 k
    let U := newtonInv q F R S M A w0 u0 k
    let C := newtonWitC q F R S M A z w0 u0 a0 b0 k
    Γ ⊢[PRAAx] coeffScale q F one W ≐ W ⋏
      coeffScale q F one U ≐ U ⋏
      packedEval q F R S W M A ≐ coeffZero q F ⋏
      coeffMul q F R S (packedDeriv q F R S W M A) U ≐ coeffUnit q F R S ⋏
      W ≐ coeffAdd q F w0 (coeffScale q F p C) := by
  intro q z W U C
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z := coeff_scale_one_scale q F p _ pos
  have hzK : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F :=
    coeff_multiple_nilpotent p k F R S (coeffUnit q F R S) k hp hk hF hR (le_refl k)
  have hf0' : Γ ⊢[PRAAx] packedEval q F R S w0 M A ≐ coeffMul q F R S z a0 :=
    hf0.eqTrans (coeff_scale_eq_mul_scaled_unit q F R S p a0 hq hF hR)
  have hinv0' : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (packedDeriv q F R S w0 M A) u0) ≐ coeffMul q F R S z b0 :=
    hinv0.eqTrans (coeff_scale_eq_mul_scaled_unit q F R S p b0 hq hF hR)
  have hex := hensel_exact_root q F R S M A z k w0 u0 a0 b0 hq hF hR hz hzK hw0 hu0 hf0' hinv0'
  refine .andI hex.andE₁ (.andI hex.andE₂.andE₁ (.andI hex.andE₂.andE₂.andE₁
    (.andI hex.andE₂.andE₂.andE₂.andE₁ ?_)))
  exact hex.andE₂.andE₂.andE₂.andE₂.eqTrans
    (sum_congr q F (.eqRefl w0) (coeff_scale_eq_mul_scaled_unit q F R S p C hq hF hR).eqSymm)

/-- Uniqueness of reduced `p`-adic roots modulo `p^k` sharing a base approximation `(w0, u0)` mod `p`. -/
theorem padic_hensel_root_unique (p k F R S M A w0 u0 b0 c1 c2 v w : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hk : Γ ⊢[PRAAx] le one k) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hw0_red : Γ ⊢[PRAAx] coeffScale (pw p k) F one w0 ≐ w0)
    (hv : Γ ⊢[PRAAx] coeffScale (pw p k) F one v ≐ v)
    (hw : Γ ⊢[PRAAx] coeffScale (pw p k) F one w ≐ w)
    (hfv : Γ ⊢[PRAAx] packedEval (pw p k) F R S v M A ≐ coeffZero (pw p k) F)
    (hfw : Γ ⊢[PRAAx] packedEval (pw p k) F R S w M A ≐ coeffZero (pw p k) F)
    (hv0 : Γ ⊢[PRAAx] v ≐ coeffAdd (pw p k) F w0 (coeffScale (pw p k) F p c1))
    (hw0 : Γ ⊢[PRAAx] w ≐ coeffAdd (pw p k) F w0 (coeffScale (pw p k) F p c2))
    (hinv0 : Γ ⊢[PRAAx] coeffSub (pw p k) F (coeffUnit (pw p k) F R S)
      (coeffMul (pw p k) F R S (packedDeriv (pw p k) F R S w0 M A) u0) ≐
        coeffScale (pw p k) F p b0) :
    Γ ⊢[PRAAx] v ≐ w := by
  let q := pw p k
  let z := coeffScale q F p (coeffUnit q F R S)
  have hq : Γ ⊢[PRAAx] le two q := le_trans hp (le_base_pw hk)
  have pos := le_trans Common.one_le_two hq
  have hz : Γ ⊢[PRAAx] coeffScale q F one z ≐ z := coeff_scale_one_scale q F p _ pos
  have hzK : Γ ⊢[PRAAx] coeffPower q F R S z k ≐ coeffZero q F :=
    coeff_multiple_nilpotent p k F R S (coeffUnit q F R S) k hp hk hF hR (le_refl k)
  have hv0' : Γ ⊢[PRAAx] v ≐ coeffAdd q F w0 (coeffMul q F R S z c1) :=
    hv0.eqTrans (sum_congr q F (.eqRefl w0) (coeff_scale_eq_mul_scaled_unit q F R S p c1 hq hF hR))
  have hw0' : Γ ⊢[PRAAx] w ≐ coeffAdd q F w0 (coeffMul q F R S z c2) :=
    hw0.eqTrans (sum_congr q F (.eqRefl w0) (coeff_scale_eq_mul_scaled_unit q F R S p c2 hq hF hR))
  have hinv0' : Γ ⊢[PRAAx] coeffSub q F (coeffUnit q F R S)
      (coeffMul q F R S (packedDeriv q F R S w0 M A) u0) ≐ coeffMul q F R S z b0 :=
    hinv0.eqTrans (coeff_scale_eq_mul_scaled_unit q F R S p b0 hq hF hR)
  exact hensel_root_unique q F R S M A z k w0 u0 b0 c1 c2 v w hq hF hR hz hzK hw0_red hv hw
    hfv hfw hv0' hw0' hinv0'

/-- Constructive uniformizer/parameter Hensel root lifting modulo `p^k`, when a reduced parameter
`X` satisfies `X^e = p • U0` (so `X^(e·k) = 0`). -/
theorem parameter_hensel_exact_root (p k F R S M A X e U0 w0 u0 a0 b0 : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hX : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXe : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X e ≐ coeffScale (pw p k) F p U0)
    (hw0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one w0 ≐ w0)
    (hu0 : Γ ⊢[PRAAx] coeffScale (pw p k) F one u0 ≐ u0)
    (hf0 : Γ ⊢[PRAAx] packedEval (pw p k) F R S w0 M A ≐ coeffMul (pw p k) F R S X a0)
    (hinv0 : Γ ⊢[PRAAx] coeffSub (pw p k) F (coeffUnit (pw p k) F R S)
      (coeffMul (pw p k) F R S (packedDeriv (pw p k) F R S w0 M A) u0) ≐
        coeffMul (pw p k) F R S X b0) :
    let q := pw p k
    let W := newtonRoot q F R S M A w0 u0 (e * k)
    let U := newtonInv q F R S M A w0 u0 (e * k)
    let C := newtonWitC q F R S M A X w0 u0 a0 b0 (e * k)
    Γ ⊢[PRAAx] coeffScale q F one W ≐ W ⋏
      coeffScale q F one U ≐ U ⋏
      packedEval q F R S W M A ≐ coeffZero q F ⋏
      coeffMul q F R S (packedDeriv q F R S W M A) U ≐ coeffUnit q F R S ⋏
      W ≐ coeffAdd q F w0 (coeffMul q F R S X C) := by
  have hzK : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X (e * k) ≐ coeffZero (pw p k) F :=
    coeff_parameter_nilpotent p k F R S X e U0 hq hF hR hXe
  exact hensel_exact_root (pw p k) F R S M A X (e * k) w0 u0 a0 b0 hq hF hR hX hzK hw0 hu0 hf0 hinv0

/-- Uniqueness of reduced parameter Hensel lifts modulo `p^k` sharing `(w0, u0)` modulo `X`
when `X^e = p • U0`. -/
theorem parameter_hensel_root_unique (p k F R S M A X e U0 w0 u0 b0 c1 c2 v w : PTm n)
    (hq : Γ ⊢[PRAAx] le two (pw p k)) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw (pw p k) F))
    (hX : Γ ⊢[PRAAx] coeffScale (pw p k) F one X ≐ X)
    (hXe : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X e ≐ coeffScale (pw p k) F p U0)
    (hw0_red : Γ ⊢[PRAAx] coeffScale (pw p k) F one w0 ≐ w0)
    (hv : Γ ⊢[PRAAx] coeffScale (pw p k) F one v ≐ v)
    (hw : Γ ⊢[PRAAx] coeffScale (pw p k) F one w ≐ w)
    (hfv : Γ ⊢[PRAAx] packedEval (pw p k) F R S v M A ≐ coeffZero (pw p k) F)
    (hfw : Γ ⊢[PRAAx] packedEval (pw p k) F R S w M A ≐ coeffZero (pw p k) F)
    (hv0 : Γ ⊢[PRAAx] v ≐ coeffAdd (pw p k) F w0 (coeffMul (pw p k) F R S X c1))
    (hw0 : Γ ⊢[PRAAx] w ≐ coeffAdd (pw p k) F w0 (coeffMul (pw p k) F R S X c2))
    (hinv0 : Γ ⊢[PRAAx] coeffSub (pw p k) F (coeffUnit (pw p k) F R S)
      (coeffMul (pw p k) F R S (packedDeriv (pw p k) F R S w0 M A) u0) ≐
        coeffMul (pw p k) F R S X b0) :
    Γ ⊢[PRAAx] v ≐ w := by
  have hzK : Γ ⊢[PRAAx] coeffPower (pw p k) F R S X (e * k) ≐ coeffZero (pw p k) F :=
    coeff_parameter_nilpotent p k F R S X e U0 hq hF hR hXe
  exact hensel_root_unique (pw p k) F R S M A X (e * k) w0 u0 b0 c1 c2 v w hq hF hR hX hzK hw0_red hv hw
    hfv hfw hv0 hw0 hinv0

end PadicAndParameterHensel

end LeanProofs.IPRA.Algebra.FiniteSeries
