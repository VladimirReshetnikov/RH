import IPRADerivations.Algebra.FiniteSeries.CoefficientPowers
import IPRADerivations.Algebra.FiniteSeries.Tables

/-! # Bounded evaluation of a coefficient table

Rows already lie in the target coefficient algebra. The tail restarts
its exponents at zero so it can be used as an explicit quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

def towerBody : PTm 2 :=
  let qF := fstT (fstT (var 1))
  let RS := sndT (fstT (var 1))
  let XA := fstT (sndT (var 1))
  coeffMul (fstT qF) (sndT qF) (fstT RS) (sndT RS)
    (coeffPower (fstT qF) (sndT qF) (fstT RS) (sndT RS) (fstT XA) (var 0))
    (entry (sndT XA) (sndT (sndT (var 1)) + var 0))

theorem tower_body_at (q F R S X A I j : PTm n) :
    Γ ⊢[PRAAx] inst2 towerBody j (crossData q F R S X A I) ≐
      coeffMul q F R S (coeffPower q F R S X j) (entry A (I+j)) := by
  ipra_eval [towerBody,crossData,subst_coeffMul,subst_coeffPower,subst_entry]

def towerTail (q F R S X I m A : PTm n) :=
  coeffSum towerBody q F m (crossData q F R S X A I)
omit [Coefficients] in
ipra_subst towerTail [subst_coeffSum,subst_crossData]

def towerEval (q F R S X D A : PTm n) := towerTail q F R S X zero D A
omit [Coefficients] in
ipra_subst towerEval [subst_towerTail]

theorem tower_tail_zero (q F R S X I A : PTm n) :
    Γ ⊢[PRAAx] towerTail q F R S X I zero A ≐ coeffZero q F :=
  coeff_sum_zero _ _ _ _

theorem tower_tail_succ (q F R S X I m A : PTm n) :
    Γ ⊢[PRAAx] towerTail q F R S X I (succ m) A ≐
      coeffAdd q F (towerTail q F R S X I m A)
        (coeffMul q F R S (coeffPower q F R S X m) (entry A (I+m))) :=
  (coeff_sum_succ _ _ _ _ _).eqTrans (sum_congr _ _ (.eqRefl _) (tower_body_at _ _ _ _ _ _ _ _))

theorem tower_eval_zero (q F R S X A : PTm n) :
    Γ ⊢[PRAAx] towerEval q F R S X zero A ≐ coeffZero q F :=
  tower_tail_zero _ _ _ _ _ _ _

theorem tower_eval_succ (q F R S X D A : PTm n) :
    Γ ⊢[PRAAx] towerEval q F R S X (succ D) A ≐
      coeffAdd q F (towerEval q F R S X D A)
        (coeffMul q F R S (coeffPower q F R S X D) (entry A D)) := by
  refine (tower_tail_succ _ _ _ _ _ _ _ _).eqTrans (sum_congr _ _ (.eqRefl _) ?_)
  exact mul_pair_congr _ _ _ _ (.eqRefl _) (entry_congr (.eqRefl _) (zero_add _))

theorem tower_eval_unit (q F R S X D A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] coeffMul q F R S (coeffUnit q F R S) (towerEval q F R S X D A) ≐
      towerEval q F R S X D A := by
  ipra_induct D using [subst_coeffMul,subst_coeffUnit,subst_towerEval]
  · ipra_rw [tower_eval_zero] using [subst_coeffMul]
    exact empty_product _ _ _ _ _
  · ipra_step [ih] with [hq,hF,hR] using [subst_coeffMul,subst_coeffUnit,subst_towerEval,pw]
    ipra_rw [tower_eval_succ] using [subst_coeffMul]
    refine (mul_add_vec _ _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans (sum_congr _ _ ih ?_)
    exact (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR).eqSymm.eqTrans
      (mul_pair_congr _ _ _ _ (coeff_power_unit _ _ _ _ _ _ hq hF hR) (.eqRefl _))

theorem tower_eval_split (q F R S X I m A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F)) :
    Γ ⊢[PRAAx] towerEval q F R S X (I+m) A ≐
      coeffAdd q F (towerEval q F R S X I A)
        (coeffMul q F R S (coeffPower q F R S X I) (towerTail q F R S X I m A)) := by
  ipra_induct m using [subst_towerEval,subst_towerTail,subst_coeffAdd,subst_coeffMul,subst_coeffPower]
  · ipra_rw [add_zero,tower_tail_zero,empty_product] using [subst_towerEval,subst_coeffAdd,subst_coeffMul]
    have unit := tower_eval_unit q F R S X I A hq hF hR
    refine Prf.eqSymm ((add_comm_vec _ _ _ _).eqTrans ?_)
    exact (sum_congr _ _ (.eqRefl _) unit.eqSymm).eqTrans
      ((zero_add_product _ _ _ _ _ _ (le_trans Common.one_le_two hq)).eqTrans unit)
  · ipra_step [ih] with [hq,hF,hR] using
      [subst_towerEval,subst_towerTail,subst_coeffAdd,subst_coeffMul,subst_coeffPower,pw]
    have pos := le_trans Common.one_le_two hq
    ipra_rw [add_succ,tower_eval_succ,tower_tail_succ,ih] using [subst_towerEval,subst_coeffAdd,subst_coeffMul]
    refine (add_assoc_vec _ _ _ _ _ pos).eqTrans (sum_congr _ _ (.eqRefl _) ?_)
    refine Prf.eqTrans (sum_congr _ _ (.eqRefl _) ?_) (mul_add_vec _ _ _ _ _ _ _ pos).eqSymm
    exact (mul_pair_congr _ _ _ _ (coeff_power_add _ _ _ _ _ _ _ hq hF hR) (.eqRefl _)).eqTrans
      (coeff_mul_assoc _ _ _ _ _ _ _ hq hF hR)

#print axioms tower_body_at
#print axioms tower_tail_zero
#print axioms tower_tail_succ
#print axioms tower_eval_zero
#print axioms tower_eval_succ
#print axioms tower_eval_unit
#print axioms tower_eval_split

end LeanProofs.IPRA.Algebra.FiniteSeries
