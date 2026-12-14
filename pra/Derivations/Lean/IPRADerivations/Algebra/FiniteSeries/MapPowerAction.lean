import IPRADerivations.Algebra.FiniteSeries.Coefficients

/-! # Transporting powers of an operator on coefficients

Once a map intertwines multiplication by G and X, it intertwines
their iterates. The unit actions are supplied separately because
the input codes need not be reduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem coeff_power_succ_mul (q F R S G i A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    let mul := coeffMul q F R S
    Γ ⊢[PRAAx] mul (coeffPower q F R S G (succ i)) A ≐ mul G (mul (coeffPower q F R S G i) A) :=
  (mul_pair_congr _ _ _ _ ((coeff_power_succ _ _ _ _ _ _).eqTrans
    (coeff_mul_comm _ _ _ _ _ _ (le_trans Common.one_le_two hq) hF)) (.eqRefl _)).eqTrans
      (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR)

def coeffActionMap (f : PTm 2) (q F R S J r s x G X : PTm n) :=
  Fm.all (inst2 f (coeffMul (Syn.shift q) (Syn.shift F) (Syn.shift R) (Syn.shift S)
    (Syn.shift G) (var 0)) (Syn.shift x) ≐ coeffMul (Syn.shift q) (Syn.shift J)
      (Syn.shift r) (Syn.shift s) (Syn.shift X) (inst2 f (var 0) (Syn.shift x)))
omit [Coefficients] in
ipra_subst coeffActionMap [subst_inst2,subst_coeffMul,Syn.subst_shift,Syn.shift_subst]

theorem coeff_action_map_at (f : PTm 2) (q F R S J r s x G X A : PTm n)
    (h : Γ ⊢[PRAAx] coeffActionMap f q F R S J r s x G X) :
    Γ ⊢[PRAAx] inst2 f (coeffMul q F R S G A) x ≐ coeffMul q J r s X (inst2 f A x) := by
  ipra_elim h at A using [coeffActionMap,subst_inst2,subst_coeffMul]

theorem map_power_action (f : PTm 2) (q F R S J r s x G X A i : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hJ : Γ ⊢[PRAAx] le one J) (hr : Γ ⊢[PRAAx] lt r (pw q J))
    (base : Γ ⊢[PRAAx] inst2 f (coeffMul q F R S (coeffUnit q F R S) A) x ≐
      coeffMul q J r s (coeffUnit q J r s) (inst2 f A x))
    (act : Γ ⊢[PRAAx] coeffActionMap f q F R S J r s x G X) :
    Γ ⊢[PRAAx] inst2 f (coeffMul q F R S (coeffPower q F R S G i) A) x ≐
      coeffMul q J r s (coeffPower q J r s X i) (inst2 f A x) := by
  ipra_induct i using [subst_inst2,subst_coeffMul,subst_coeffPower]
  · ipra_rw [coeff_power_zero,coeff_power_zero] using [subst_inst2,subst_coeffMul]
    exact base
  · ipra_step [ih] with [hq,hF,hR,hJ,hr,act] using
      [subst_inst2,subst_coeffMul,subst_coeffPower,subst_coeffActionMap,pw]
    refine (congrInst2 f (coeff_power_succ_mul _ _ _ _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans ?_
    refine (coeff_action_map_at _ _ _ _ _ _ _ _ _ _ _ _ act).eqTrans ?_
    exact (mul_pair_congr _ _ _ _ (.eqRefl _) ih).eqTrans
      (coeff_power_succ_mul _ _ _ _ _ _ _ hq hJ hr).eqSymm

#print axioms coeff_power_succ_mul
#print axioms coeff_action_map_at
#print axioms map_power_action

end LeanProofs.IPRA.Algebra.FiniteSeries
