import IPRADerivations.Foundations.BoundedInductTactic
import IPRADerivations.Algebra.FiniteSeries.UpperBound
import IPRADerivations.Algebra.FiniteSeries.LinearForm

/-! # Upper support bounds for sums and linear forms

A common strict upper bound on the input degrees is preserved by
linear combinations with arbitrary coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_bound_length (q F N A b : PTm n) (h : Γ ⊢[PRAAx] le N b) :
    Γ ⊢[PRAAx] jetBound q F N A b := by
  unfold jetBound
  ipra_enter [hi,hb] with [h]
  exact le_lt_absurd _ (le_trans h hb) hi

theorem jet_bound_add (q F N A B b : PTm n)
    (hA : Γ ⊢[PRAAx] jetBound q F N A b) (hB : Γ ⊢[PRAAx] jetBound q F N B b) :
    Γ ⊢[PRAAx] jetBound q F N (jetAdd q F N A B) b := by
  unfold jetBound
  ipra_enter [hi,hb] with [hA,hB] using [subst_jetBound,subst_jetAdd]
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans ?_
  exact (sum_congr _ _ (jet_bound_at _ _ _ _ _ _ hA hi hb)
    (jet_bound_at _ _ _ _ _ _ hB hi hb)).eqTrans (empty_add_empty _ _)

theorem jet_bound_sum (f : PTm 2) (q F N m x b : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetBound (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 f (var 0) (Syn.shift x)) (Syn.shift b))) :
    Γ ⊢[PRAAx] jetBound q F N (jetSum f q F N m x) b := by
  ipra_binduct_upto m using [subst_jetBound,subst_jetSum]
  · ipra_rw [jet_sum_zero] using [subst_jetBound]
    unfold jetBound
    ipra_enter [hi,_hb] using [subst_jetZero]
    exact jet_zero_at _ _ _ _ hi
  · ipra_step [ih,hi] using [subst_jetBound,subst_jetSum]
    ipra_rw [jet_sum_succ] using [subst_jetBound]
    exact jet_bound_add _ _ _ _ _ _ ih (rows.allOpen.wk2.impE hi)

theorem linear_form_bound (q F R S N t A Z b : PTm n)
    (rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift t) ⟶
      jetBound (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (entry (Syn.shift Z) (var 0)) (Syn.shift b))) :
    Γ ⊢[PRAAx] jetBound q F N (linearForm q F R S N t A Z) b := by
  unfold linearForm
  refine jet_bound_sum _ _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_formData]
  ipra_rw [form_at] using [subst_jetBound]
  exact jet_bound_act _ _ _ _ _ _ _ _ (rows.allOpen.wk.impE hi)

#print axioms jet_bound_length
#print axioms jet_bound_add
#print axioms jet_bound_sum
#print axioms linear_form_bound

end LeanProofs.IPRA.Algebra.FiniteSeries
