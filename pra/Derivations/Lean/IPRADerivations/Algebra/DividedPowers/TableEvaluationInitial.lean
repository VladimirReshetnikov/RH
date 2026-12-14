import IPRADerivations.Algebra.DividedPowers.TableEvaluation
import IPRADerivations.Algebra.FiniteSeries.BinomialInitial
import IPRADerivations.Algebra.FiniteSeries.UnitTail

/-! # Constant term of a divided-power substitution

The argument has zero constant term, so every positive power makes
zero contribution to the initial row. The zeroth power contributes
the coefficient unit, even when the outer code is unreduced. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.DividedPowers

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Coefficients

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem eval_table_at_zero (q F R S d N X A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hX : Γ ⊢[PRAAx] entry X zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (evalTable q F R S d (succ N) X A) zero ≐
      coeffMul q F R S (entry A zero) (coeffUnit q F R S) := by
  have hN := Common.one_le_succ (Γ := Γ) N
  unfold evalTable
  ipra_induct d using [subst_entry,subst_tableTaylor,subst_coeffMul,subst_coeffUnit]
  · refine (entry_congr (table_taylor_succ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (jet_add_at _ _ _ _ _ _ hN).eqTrans (Prf.eqTrans ?_ (zero_add_product _ _ _ _ _ _ hq))
    refine sum_congr _ _ ((entry_congr (table_taylor_zero _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
      (jet_zero_at _ _ _ _ hN)) ?_
    refine (jet_act_at _ _ _ _ _ _ _ _ hN).eqTrans (mul_pair_congr _ _ _ _ (.eqRefl _) ?_)
    exact (entry_congr (table_power_zero _ _ _ _ _ _) (.eqRefl _)).eqTrans (jet_unit_at_zero _ _ _ _ _ hN)
  · ipra_step [ih] with [hq,hN,hX] using
      [subst_entry,subst_tableTaylor,subst_coeffMul,subst_coeffUnit,subst_coeffZero]
    refine (entry_congr (table_taylor_succ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (jet_add_at _ _ _ _ _ _ hN).eqTrans ((add_comm_vec _ _ _ _).eqTrans ?_)
    refine (sum_congr _ _ ?_ ih).eqTrans (zero_add_product _ _ _ _ _ _ hq)
    refine (jet_act_at _ _ _ _ _ _ _ _ hN).eqTrans ?_
    refine (mul_pair_congr _ _ _ _ (.eqRefl _) ?_).eqTrans (empty_product _ _ _ _ _)
    refine (entry_congr (table_power_succ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact (table_mul_at _ _ _ _ _ _ _ _ hN).eqTrans
      (binomial_zero_right _ _ _ _ _ _ _ _ ((jet_entry _ _).eqTrans hX))

theorem eval_table_zero_at_zero (q F R S d N X A : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hX : Γ ⊢[PRAAx] entry X zero ≐ coeffZero q F)
    (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (evalTable q F R S d (succ N) X A) zero ≐ coeffZero q F :=
  (eval_table_at_zero _ _ _ _ _ _ _ _ hq hX).eqTrans
    ((mul_pair_congr _ _ _ _ hA (.eqRefl _)).eqTrans (empty_left_product _ _ _ _ _))

theorem eval_table_unit_at_zero (q F R S d N X A : PTm n)
    (hq : Γ ⊢[PRAAx] le two q) (hF : Γ ⊢[PRAAx] le one F) (hR : Γ ⊢[PRAAx] lt R (pw q F))
    (hX : Γ ⊢[PRAAx] entry X zero ≐ coeffZero q F) (hA : Γ ⊢[PRAAx] entry A zero ≐ coeffUnit q F R S) :
    Γ ⊢[PRAAx] entry (evalTable q F R S d (succ N) X A) zero ≐ coeffUnit q F R S :=
  (eval_table_at_zero _ _ _ _ _ _ _ _ (le_trans Common.one_le_two hq) hX).eqTrans
    ((mul_pair_congr _ _ _ _ hA (.eqRefl _)).eqTrans (unit_square _ _ _ _ hq hF hR))

#print axioms eval_table_at_zero
#print axioms eval_table_zero_at_zero
#print axioms eval_table_unit_at_zero

end LeanProofs.IPRA.Algebra.DividedPowers
