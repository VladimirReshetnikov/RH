import IPRADerivations.Core.Integers

/-! # Substitution under a binder for signed terms -/

set_option autoImplicit false

namespace LeanProofs.IPRA.ZT

open LeanProofs.ConciseIPRA
open Syn

variable {n : ℕ}

theorem subst_up_shift {m : ℕ} (σ : Fin n → PTm m) (c : ZT n) :
    (c.subst fun i => var i.succ).subst (Syn.up σ) =
      (c.subst σ).subst (fun i => var i.succ) :=
  congrArg₂ ZT.mk (Syn.subst_up_shift σ c.pos) (Syn.subst_up_shift σ c.neg)

theorem subst_inst_shift (l : PTm n) (c : ZT n) :
    (c.subst fun i => var i.succ).subst (Syn.inst l) = c := by
  change (⟨Syn.subst (Syn.inst l) (Syn.shift c.pos), Syn.subst (Syn.inst l) (Syn.shift c.neg)⟩ : ZT n) = c
  simp only [Syn.subst_inst_shift]

#print axioms subst_up_shift
#print axioms subst_inst_shift

end LeanProofs.IPRA.ZT
