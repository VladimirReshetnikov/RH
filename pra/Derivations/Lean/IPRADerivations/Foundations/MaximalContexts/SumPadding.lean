import IPRADerivations.Foundations.BlockedSum
import IPRADerivations.Foundations.MaximalContexts.Instances

/-! Pad a sum by a zero tail in a generated model.
Each term beyond the cutoff may have its own proof of vanishing. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.BlockedSum (sum_trim)
open LeanProofs.IPRA.Foundations.MaximalContexts (Uses close prepend)

variable {M : PRAModel} {u : M.V}

theorem model_sum_trim (gen : Generated M u) (f : PTm 2) (q x K N : PTm 1) {R : PTm 1}
    (h : le K N ∈ theory M u)
    (tail : ∀ i : PTm 1, lt i N ∈ theory M u → le K i ∈ theory M u →
      (inst2 f i x ≐ zero) ∈ theory M u)
    (rows : (R ≐ rem (ap2 (sumF f) K x) q) ∈ theory M u) :
    (R ≐ rem (ap2 (sumF f) N x) q) ∈ theory M u := by
  have zeros : Fm.all (lt (var 0) (Syn.shift N) ⟶ le (Syn.shift K) (var 0) ⟶
      inst2 f (var 0) (Syn.shift x) ≐ zero) ∈ theory M u := by
    rw [all_iff gen]
    simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_le,subst_inst2,PTm.subst_zero,
      Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
    exact tail
  have nil : Uses (theory M u) [] := by simp [Uses]
  have ctx := prepend h (prepend zeros (prepend rows nil))
  exact close (maximal M u) ctx (Prf.hyp2.eqTrans
    (congrAp2 remF (sum_trim f x K N Prf.hyp0 Prf.hyp1).eqSymm (.eqRefl q)))

#print axioms model_sum_trim

end LeanProofs.IPRA.Foundations.GeneratedModels
