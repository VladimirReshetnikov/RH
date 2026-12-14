import IPRADerivations.Algebra.FiniteSeries.Coefficients

/-! A coefficient homomorphism may change the modulus, the width and
the multiplication table. Its program takes the coefficient first
and a parameter second. The four laws are hypotheses in iPRA. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def homAdd (f : PTm 2) (Q D p I x A B : PTm n) :=
  inst2 f (coeffAdd Q D A B) x ≐ coeffAdd p I (inst2 f A x) (inst2 f B x)
omit [Coefficients] in
ipra_subst homAdd [subst_inst2,subst_coeffAdd]

def homMul (f : PTm 2) (Q D R S p I r s x A B : PTm n) :=
  inst2 f (coeffMul Q D R S A B) x ≐ coeffMul p I r s (inst2 f A x) (inst2 f B x)
omit [Coefficients] in
ipra_subst homMul [subst_inst2,subst_coeffMul]

def coeffHom (f : PTm 2) (Q D R S p I r s x : PTm n) :=
  inst2 f (coeffZero Q D) x ≐ coeffZero p I ⋏
  inst2 f (coeffUnit Q D R S) x ≐ coeffUnit p I r s ⋏
  Fm.all (Fm.all (homAdd f (Syn.shift (Syn.shift Q)) (Syn.shift (Syn.shift D))
    (Syn.shift (Syn.shift p)) (Syn.shift (Syn.shift I)) (Syn.shift (Syn.shift x))
    (var 1) (var 0))) ⋏
  Fm.all (Fm.all (homMul f (Syn.shift (Syn.shift Q)) (Syn.shift (Syn.shift D))
    (Syn.shift (Syn.shift R)) (Syn.shift (Syn.shift S)) (Syn.shift (Syn.shift p))
    (Syn.shift (Syn.shift I)) (Syn.shift (Syn.shift r)) (Syn.shift (Syn.shift s))
    (Syn.shift (Syn.shift x)) (var 1) (var 0)))
omit [Coefficients] in
ipra_subst coeffHom [subst_inst2,subst_coeffZero,subst_coeffUnit,subst_homAdd,subst_homMul,
  Syn.subst_shift,Syn.shift_subst]

theorem coeff_map_add (f : PTm 2) (Q D R S p I r s x A B : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] inst2 f (coeffAdd Q D A B) x ≐ coeffAdd p I (inst2 f A x) (inst2 f B x) := by
  have law := h.andE₂.andE₂.andE₁
  change Γ ⊢[PRAAx] homAdd f Q D p I x A B
  ipra_elims law at [A,B] using [subst_homAdd]

theorem coeff_map_mul (f : PTm 2) (Q D R S p I r s x A B : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] inst2 f (coeffMul Q D R S A B) x ≐
      coeffMul p I r s (inst2 f A x) (inst2 f B x) := by
  have law := h.andE₂.andE₂.andE₂
  change Γ ⊢[PRAAx] homMul f Q D R S p I r s x A B
  ipra_elims law at [A,B] using [subst_homMul]

theorem coeff_map_sum (f g u : PTm 2) (Q D R S p I r s x m y z : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      inst2 f (inst2 g (var 0) (Syn.shift y)) (Syn.shift x) ≐ inst2 u (var 0) (Syn.shift z))) :
    Γ ⊢[PRAAx] inst2 f (coeffSum g Q D m y) x ≐ coeffSum u p I m z := by
  ipra_induct_upto m using [subst_inst2,subst_coeffSum]
  · refine (congrInst2 f (coeff_sum_zero g Q D y) (.eqRefl x)).eqTrans ?_
    exact h.andE₁.eqTrans (coeff_sum_zero u p I z).eqSymm
  · ipra_step [ih,hi] with [h] using [subst_coeffHom,subst_inst2,subst_coeffSum]
    refine (congrInst2 f (coeff_sum_succ g _ _ _ _) (.eqRefl _)).eqTrans
      (Prf.eqTrans ?_ (coeff_sum_succ u _ _ _ _).eqSymm)
    exact (coeff_map_add f _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
      (sum_congr _ _ ih (rows.allOpen.wk2.impE hi))

theorem coeff_map_power (f : PTm 2) (Q D R S p I r s x A m : PTm n)
    (h : Γ ⊢[PRAAx] coeffHom f Q D R S p I r s x) :
    Γ ⊢[PRAAx] inst2 f (coeffPower Q D R S A m) x ≐ coeffPower p I r s (inst2 f A x) m := by
  ipra_induct m using [subst_inst2,subst_coeffPower]
  · refine (congrInst2 f (coeff_power_zero Q D R S A) (.eqRefl x)).eqTrans ?_
    exact h.andE₂.andE₁.eqTrans (coeff_power_zero _ _ _ _ _).eqSymm
  · ipra_step [ih] with [h] using [subst_coeffHom,subst_inst2,subst_coeffPower]
    refine (congrInst2 f (coeff_power_succ _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (Prf.eqTrans ?_ (coeff_power_succ _ _ _ _ _ _).eqSymm)
    exact (coeff_map_mul f _ _ _ _ _ _ _ _ _ _ _ h).eqTrans
      (mul_pair_congr _ _ _ _ ih (.eqRefl _))

#print axioms subst_homAdd
#print axioms subst_homMul
#print axioms subst_coeffHom
#print axioms coeff_map_add
#print axioms coeff_map_mul
#print axioms coeff_map_sum
#print axioms coeff_map_power

end LeanProofs.IPRA.Algebra.FiniteSeries
