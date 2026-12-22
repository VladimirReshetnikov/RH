import IPRADerivations.Foundations.SequenceEvaluation
import IPRADerivations.Foundations.FilteredSum
import IPRADerivations.Foundations.FilteredEnumerationCode
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Core.LogicTactics

/-! # Sums over the stored list of retained indices

An arbitrary summand can use its own parameter. Only its vanishing
at discarded positions is required. The empty list is allowed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.FilteredEnumerationCode

open_ipra
open FilteredEnumeration (rank)
open SequenceEvaluation (applyEntry apply_entry_at)
open LeanProofs.IPRA.Signum (sg sg_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem rank_value (K f : PTm 2) (P y x i : PTm n)
    (hi : Γ ⊢[PRAAx] lt i P) (off : Γ ⊢[PRAAx] (inst2 K i y ≐ zero) ⟶ (inst2 f i x ≐ zero)) :
    Γ ⊢[PRAAx] inst2 f i x ≐ sg (inst2 K i y) *
      inst2 (applyEntry f) (rank K i y) (pairT (list K P y) x) := by
  ipra_cases (eq_or_ne (inst2 K i y) zero) as [offK,h] with [hi,off]
  · exact (off.impE offK).eqTrans (mul_eq_zero_of_left ((Common.congrSg offK).eqTrans sg_zero)).eqSymm
  · have a := Common.sg_of_one_le (OrderTactics.one_le_of_ne_zero h)
    have ix := (listed K P y i hi h).andE₂
    exact Prf.eqSymm ((congrMul a ((apply_entry_at f _ _ _).eqTrans (congrInst2 f ix (.eqRefl x)))).eqTrans
      (one_mul _))

theorem sum_list (K f : PTm 2) (P y x : PTm n)
    (off : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift P) ⟶
      (inst2 K (var 0) (Syn.shift y) ≐ zero) ⟶ (inst2 f (var 0) (Syn.shift x) ≐ zero))) :
    Γ ⊢[PRAAx] ap2 (sumF (applyEntry f)) (count K P y) (pairT (list K P y) x) ≐
      ap2 (sumF f) P x := by
  refine FilteredSum.filtered_sum K _ _ _ _ _ _ ?_
  ipra_enter [hi] using [subst_list]
  exact rank_value K f _ _ _ _ hi (off.allOpen.wk.impE hi)

#print axioms sum_list

end LeanProofs.IPRA.Foundations.FilteredEnumerationCode
