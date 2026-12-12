import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitFieldCover
import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.MonicCompare

/-! The orbit product has a prime-field word at every exponent.
The bounded search for the first root therefore has the required
witness for every least unit exponent. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.Primitive

open_ipra exports
open WordField (valid power power_lt subst_power subst_valid subst_atPower subst_product)
open WordField.Monic (encode_lt evaluate_product subst_encode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p d H : PTm n}

theorem encoded_factors (h : Γ ⊢[PRAAx] valid p d H) (g a : PTm n) :
    Γ ⊢[PRAAx] factors p d H g (WordField.Monic.encode p d H (power p d H g a)) a := by
  unfold factors
  ipra_enter [hb] with [h] using [subst_valid,subst_atPower,subst_encode,subst_power,subst_product]
  exact evaluate_product h (power_lt h _ _) (power_lt h _ _)

theorem word_exists (h : Γ ⊢[PRAAx] valid p d H) (g a : PTm n) :
    Γ ⊢[PRAAx] descends p d H g a := by
  refine .exI (WordField.Monic.encode p d H (power p d H g a)) ?_
  simp [Syn.inst_zero,Syn.subst_inst_shift,subst_factors]
  exact .andI (encode_lt h (power_lt h _ _)) (encoded_factors h g a)

theorem field_descent (h : Γ ⊢[PRAAx] valid p d H) (g : PTm n) :
    Γ ⊢[PRAAx] descent p d H g := by
  unfold descent
  ipra_enter [ha,u,f] with [h] using [subst_valid,WordField.subst_size,subst_leader,subst_descends]
  exact word_exists h _ _

#print axioms encoded_factors
#print axioms word_exists
#print axioms field_descent

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Labels.Primitive
