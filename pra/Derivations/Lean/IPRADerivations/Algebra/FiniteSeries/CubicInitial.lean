import IPRADerivations.Algebra.FiniteSeries.CubicIteration
import IPRADerivations.Algebra.FiniteSeries.ConstantCoefficient

/-! # Every cubic iterate has zero constant coefficient

At zero the two terms containing the indeterminate vanish.
The remaining cube vanishes by the induction hypothesis. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem cubic_step_initial (q F R S N a Y X : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (hN : Γ ⊢[PRAAx] le one N)
    (hy : Γ ⊢[PRAAx] entry Y zero ≐ coeffZero q F) (hx : Γ ⊢[PRAAx] entry X zero ≐ coeffZero q F) :
    Γ ⊢[PRAAx] entry (cubicStep q F R S N a Y X) zero ≐ coeffZero q F := by
  have prod (A B : PTm n) (low : Γ ⊢[PRAAx] entry B zero ≐ coeffZero q F) :=
    (jet_mul_at_zero q F R S N A B hq hN).eqTrans
      ((mul_pair_congr _ _ _ _ (.eqRefl _) low).eqTrans (empty_product _ _ _ _ _))
  have plus (A B : PTm n) (l : Γ ⊢[PRAAx] entry A zero ≐ coeffZero q F)
      (r : Γ ⊢[PRAAx] entry B zero ≐ coeffZero q F) :=
    (jet_add_at q F N A B zero hN).eqTrans ((sum_congr q F l r).eqTrans (empty_add_empty _ _))
  refine plus _ _ (plus _ _ (prod _ _ hy) ?_) ?_
  · exact (jet_act_at _ _ _ _ _ _ _ zero hN).eqTrans
      ((mul_pair_congr _ _ _ _ (.eqRefl _) (prod _ _ hy)).eqTrans (empty_product _ _ _ _ _))
  · exact (jet_scale_at _ _ _ _ _ zero hN).eqTrans
      ((scalar_right_congr _ _ _ (prod _ _ hx)).eqTrans (scalar_zero_vec _ _ _))

theorem cubic_iteration_initial (q F R S d a i : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] entry (cubicIteration q F R S d a i) zero ≐ coeffZero q F := by
  ipra_induct i using [subst_entry,subst_cubicIteration,subst_coeffZero]
  · refine (entry_congr (cubic_iteration_zero _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    exact jet_zero_at _ _ _ zero (Common.one_le_succ _)
  · ipra_step [ih] with [hq] using [subst_entry,subst_cubicIteration,subst_coeffZero]
    refine (entry_congr (cubic_iteration_succ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine cubic_step_initial _ _ _ _ _ _ _ _ hq (Common.one_le_succ _) ?_ ih
    exact jet_monomial_miss _ _ _ _ _ zero (Common.one_le_succ _) (.impI (succ_ne_zero .hyp0))

#print axioms cubic_step_initial
#print axioms cubic_iteration_initial

end LeanProofs.IPRA.Algebra.FiniteSeries
