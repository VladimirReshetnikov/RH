import IPRADerivations.Core.InductTactics

/-! # Substituting a shifted signed term under a binder -/

set_option autoImplicit false

namespace LeanProofs.IPRA.InductTactics

open_ipra

theorem ztShift_subst_up {n k : ℕ} (σ : Fin n → PTm k) (A : ZT n) :
    (ztShift A).subst (Syn.up σ) = ztShift (A.subst σ) := by
  simp only [ztShift,ZT.subst,Syn.subst_subst,Syn.up_succ,Syn.subst_var,Syn.shift]

#print axioms ztShift_subst_up

end LeanProofs.IPRA.InductTactics
