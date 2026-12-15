import IPRADerivations.Algebra.FiniteSeries.CoefficientBinomial

/-! Power laws for finite series coefficients. A power always absorbs the
unit, even if its base is given by an unreduced coefficient code. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_power_congr (p F R S : PTm n) {A B a b : PTm n}
    (hab : Γ ⊢[PRAAx] A ≐ B) (he : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] coeffPower p F R S A a ≐ coeffPower p F R S B b := by
  ipra_rw [hab,he] using [subst_coeffPower]

theorem coeff_power_unit (p F R S A k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffMul p F R S (coeffUnit p F R S) (coeffPower p F R S A k) ≐
      coeffPower p F R S A k := by
  ipra_induct k using [subst_coeffMul,subst_coeffUnit,subst_coeffPower]
  · ipra_rw [coeff_power_zero] using [subst_coeffMul]
    exact unit_square p F R S hp hF hR
  · ipra_step [ih] with [hp,hF,hR] using [subst_coeffMul,subst_coeffUnit,subst_coeffPower]
    ipra_rw [coeff_power_succ] using [subst_coeffMul]
    exact (coeff_mul_assoc _ _ _ _ _ _ _ hp hF hR).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ ih (.eqRefl _))

theorem one_fixes_power (q F R S V i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F)
    (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffScale q F one (coeffPower q F R S V i) ≐ coeffPower q F R S V i := by
  have norm := coeff_power_unit q F R S V i hq hF hR
  exact (scalar_right_congr _ _ _ norm.eqSymm).eqTrans
    ((one_product _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans norm)

theorem coeff_power_add (p F R S A a b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffPower p F R S A (a+b) ≐
      coeffMul p F R S (coeffPower p F R S A a) (coeffPower p F R S A b) := by
  ipra_induct b using [subst_coeffPower,subst_coeffMul]
  · ipra_rw [add_zero,coeff_power_zero] using [subst_coeffPower,subst_coeffMul]
    exact (coeff_power_unit _ _ _ _ _ _ hp hF hR).eqSymm.eqTrans
      (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hp) hF)
  · ipra_step [ih] with [hp,hF,hR] using [subst_coeffPower,subst_coeffMul]
    ipra_rw [add_succ,coeff_power_succ,coeff_power_succ,ih] using [subst_coeffPower,subst_coeffMul]
    exact coeff_mul_assoc _ _ _ _ _ _ _ hp hF hR

theorem coeff_power_mul (p F R S A a b : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffPower p F R S A (a*b) ≐
      coeffPower p F R S (coeffPower p F R S A a) b := by
  ipra_induct b using [subst_coeffPower]
  · ipra_rw [mul_zero,coeff_power_zero,coeff_power_zero] using [subst_coeffPower]
  · ipra_step [ih] with [hp,hF,hR] using [subst_coeffPower]
    ipra_rw [mul_succ,coeff_power_add _ _ _ _ _ _ _ hp hF hR,ih,coeff_power_succ]
      using [subst_coeffPower,subst_coeffMul]

theorem coeff_power_commute (q F R S A i j : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffPower q F R S A i) j ≐
      coeffPower q F R S (coeffPower q F R S A j) i :=
  (coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
    ((coeff_power_congr _ _ _ _ (.eqRefl _) (mul_comm _ _)).eqTrans
      (coeff_power_mul _ _ _ _ _ _ _ hq hF hR))

theorem coeff_power_factor_period (q F R S Z a b : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (period : Γ ⊢[PRAAx] coeffPower q F R S Z (a*b) ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] coeffPower q F R S (coeffPower q F R S Z b) a ≐ coeffUnit q F R S :=
  (coeff_power_commute _ _ _ _ _ _ _ hq hF hR).eqTrans
    ((coeff_power_mul _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans period)

theorem coeff_power_product (p F R S A B k : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw p F)) :
    Γ ⊢[PRAAx] coeffPower p F R S (coeffMul p F R S A B) k ≐
      coeffMul p F R S (coeffPower p F R S A k) (coeffPower p F R S B k) := by
  ipra_induct k using [subst_coeffPower,subst_coeffMul]
  · ipra_rw [coeff_power_zero,coeff_power_zero,coeff_power_zero] using [subst_coeffMul]
    exact (unit_square p F R S hp hF hR).eqSymm
  · ipra_step [ih] with [hp,hF,hR] using [subst_coeffPower,subst_coeffMul]
    ipra_scope i sh Δ shifting [p,F,R,S,A,B]
    refine (coeff_power_succ _ _ _ _ _ _).eqTrans ((mul_pair_congr _ _ _ _ ih (.eqRefl _)).eqTrans ?_)
    refine (coeff_mul_assoc _ _ _ _ _ _ _ hp hF hR).eqSymm.eqTrans ?_
    exact (mul_pair_congr _ _ _ _ (pair_first p' F' R' S' A' B' i i hp hF hR) (.eqRefl _)).eqTrans
      (pair_second _ _ _ _ _ _ _ _ hp hF hR)

#print axioms coeff_power_congr
#print axioms coeff_power_unit
#print axioms one_fixes_power
#print axioms coeff_power_add
#print axioms coeff_power_mul
#print axioms coeff_power_commute
#print axioms coeff_power_factor_period
#print axioms coeff_power_product

end LeanProofs.IPRA.Algebra.FiniteSeries
