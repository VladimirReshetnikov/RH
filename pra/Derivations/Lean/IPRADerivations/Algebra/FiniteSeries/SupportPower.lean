import IPRADerivations.Algebra.FiniteSeries.Support
import IPRADerivations.Algebra.FiniteSeries.Constants
import IPRADerivations.Algebra.FiniteSeries.TableSums
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Powers and finite sums supported on allowed indices -/

set_option autoImplicit false
set_option maxHeartbeats 1590000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Algebra.FiniteSeries

open_ipra
open Coefficients
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_sequence sequence_decode)

variable [Coefficients] {n : ℕ} {Γ : List (Fm PTm n)}

theorem jet_support_const (f : PTm 2) (x q F N X : PTm n)
    (hz : Γ ⊢[PRAAx] inst2 f zero x ≐ zero) :
    Γ ⊢[PRAAx] jetSupport f x q F N (jetConst q F N X) := by
  unfold jetSupport jetConst
  ipra_enter [hi,out] with [hz] using [subst_inst2,subst_sequence,subst_constantData]
  ipra_scope i sh Δ shifting [x]
  refine (sequence_decode constantBody hi).eqTrans ?_
  ipra_cases (zero_or_succ i) as [z,s] with [out,hz]
  · exact .botE _ (out.impE ((congrInst2 f z (.eqRefl x')).eqTrans hz))
  · ipra_rw [s,constant_succ] using [subst_inst2]

theorem jet_support_power (f : PTm 2) (x q F R S N A m : PTm n)
    (hz : Γ ⊢[PRAAx] inst2 f zero x ≐ zero) (closed : Γ ⊢[PRAAx] supportClosed f x N)
    (hA : Γ ⊢[PRAAx] jetSupport f x q F N A) :
    Γ ⊢[PRAAx] jetSupport f x q F N (jetPower q F R S N A m) := by
  ipra_binduct m using [subst_jetSupport,subst_jetPower]
  · ipra_rw [jet_power_zero] using [subst_jetSupport]
    exact jet_support_const _ _ _ _ _ _ hz
  · ipra_step [ih] with [hA,closed] using [subst_jetSupport,subst_supportClosed,subst_jetPower]
    ipra_rw [jet_power_succ] using [subst_jetSupport]
    exact jet_support_mul _ _ _ _ _ _ _ _ _ closed ih hA

theorem jet_support_add (f : PTm 2) (x q F N A B : PTm n)
    (hA : Γ ⊢[PRAAx] jetSupport f x q F N A) (hB : Γ ⊢[PRAAx] jetSupport f x q F N B) :
    Γ ⊢[PRAAx] jetSupport f x q F N (jetAdd q F N A B) := by
  unfold jetSupport
  ipra_enter [hi,out] with [hA,hB] using [subst_jetSupport,subst_inst2,subst_jetAdd]
  refine (jet_add_at _ _ _ _ _ _ hi).eqTrans ?_
  exact (sum_congr _ _ (jet_support_at _ _ _ _ _ _ _ hA hi out)
    (jet_support_at _ _ _ _ _ _ _ hB hi out)).eqTrans (empty_add_empty _ _)

theorem jet_support_act (f : PTm 2) (x q F R S N X A : PTm n) (hA : Γ ⊢[PRAAx] jetSupport f x q F N A) :
    Γ ⊢[PRAAx] jetSupport f x q F N (jetAct q F R S N X A) := by
  unfold jetSupport
  ipra_enter [hi,hd] with [hA] using [subst_inst2,subst_jetSupport,subst_jetAct]
  refine (jet_act_at _ _ _ _ _ _ _ _ hi).eqTrans ?_
  exact (mul_pair_congr _ _ _ _ (.eqRefl _) (jet_support_at _ _ _ _ _ _ _ hA hi hd)).eqTrans
    (empty_product _ _ _ _ _)

theorem jet_support_scale (f : PTm 2) (x q F N c A : PTm n) (hA : Γ ⊢[PRAAx] jetSupport f x q F N A) :
    Γ ⊢[PRAAx] jetSupport f x q F N (jetScale q F N c A) := by
  unfold jetSupport
  ipra_enter [hi,hd] with [hA] using [subst_inst2,subst_jetSupport,subst_jetScale]
  refine (jet_scale_at _ _ _ _ _ _ hi).eqTrans ?_
  exact (scalar_right_congr _ _ _ (jet_support_at _ _ _ _ _ _ _ hA hi hd)).eqTrans
    (scalar_zero_vec _ _ _)

theorem jet_support_sum (f g : PTm 2) (x q F N m y : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      jetSupport f (Syn.shift x) (Syn.shift q) (Syn.shift F) (Syn.shift N)
        (inst2 g (var 0) (Syn.shift y)))) :
    Γ ⊢[PRAAx] jetSupport f x q F N (jetSum g q F N m y) := by
  ipra_binduct_upto m using [subst_jetSupport,subst_jetSum]
  · ipra_rw [jet_sum_zero] using [subst_jetSupport]
    unfold jetSupport
    ipra_enter [hi,_out] using [subst_jetZero]
    exact jet_zero_at _ _ _ _ hi
  · ipra_step [ih,hi] using [subst_jetSupport,subst_jetSum]
    ipra_rw [jet_sum_succ] using [subst_jetSupport]
    exact jet_support_add _ _ _ _ _ _ _ ih (h.allOpen.wk2.impE hi)

#print axioms jet_support_const
#print axioms jet_support_power
#print axioms jet_support_add
#print axioms jet_support_act
#print axioms jet_support_scale
#print axioms jet_support_sum

end LeanProofs.IPRA.Algebra.FiniteSeries
