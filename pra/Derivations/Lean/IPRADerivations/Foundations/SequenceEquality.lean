import IPRADerivations.Foundations.SequenceComposition

/-!
# Literal equality of sequences constructed by the checked stack program

Two fixed primitive-recursive sequence bodies, possibly at different
persistent parameters, construct the same natural-number code when every
in-range body value agrees. The shared induction in
`SequenceComposition.stack_congr_bounded` compares their reverse stacks.
Its induction formula is quantifier-free. The pointwise agreement
hypothesis stays in the fixed context.

This criterion applies to codes built by `MasterCertificate.sequence`.
-/

namespace LeanProofs.IPRA.Foundations.SequenceEquality

open_ipra exports
open LeanProofs.IPRA.Foundations.MasterCertificate
  (stack sequence)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def agree (A B : PTm 2) (N x y : PTm n) : Fm PTm n :=
  .all (lt (var 0) (Syn.shift N) ⟶ (inst2 A (var 0) (Syn.shift x) ≐ inst2 B (var 0) (Syn.shift y)))

@[simp] theorem subst_agree {m : ℕ} (σ : Fin n → PTm m) (A B : PTm 2) (N x y : PTm n) :
    (agree A B N x y).subst σ = agree A B (Syn.subst σ N) (Syn.subst σ x) (Syn.subst σ y) := by
  ipra_ind_simp [agree, Fm.subst_all, subst_lt, subst_inst2, Syn.up_zero, Syn.up_succ, Syn.subst_shift, Syn.shift_subst]

@[simp] theorem subst_stack {m : ℕ} (σ : Fin n → PTm m) (A : PTm 2) (N x : PTm n) :
    Syn.subst σ (stack A N x) = stack A (Syn.subst σ N) (Syn.subst σ x) := subst_ap2 _ _ _ _

theorem agree_at (A B : PTm 2) (N x y i : PTm n) (h : Γ ⊢[PRAAx] agree A B N x y)
    (hi : Γ ⊢[PRAAx] lt i N) : Γ ⊢[PRAAx] inst2 A i x ≐ inst2 B i y := by
  have rule : Γ ⊢[PRAAx] lt i N ⟶ (inst2 A i x ≐ inst2 B i y) := by
    ipra_simpa_inst [agree,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_inst2] using Prf.allE i h
  exact .impE rule hi

theorem stack_equal (A B : PTm 2) (N x y : PTm n) (h : Γ ⊢[PRAAx] agree A B N x y) :
    Γ ⊢[PRAAx] stack A N x ≐ stack B N y :=
  SequenceComposition.stack_congr_bounded A B N x y h

theorem sequence_equal (A B : PTm 2) (N x y : PTm n) (h : Γ ⊢[PRAAx] agree A B N x y) :
    Γ ⊢[PRAAx] sequence A N x ≐ sequence B N y :=
  SequenceComposition.sequence_congr_bounded A B N x y h

theorem constructed_sequence_equality (A B : PTm 2) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (agree A B (var 0) (var 1) (var 2) ⟶
        (sequence A (var 0) (var 1) ≐ sequence B (var 0) (var 2))) :=
  closeUniv 3 (.impI (sequence_equal A B _ _ _ Prf.hyp0))

#print axioms agree_at
#print axioms stack_equal
#print axioms sequence_equal
#print axioms constructed_sequence_equality

end LeanProofs.IPRA.Foundations.SequenceEquality

export_ipra Foundations.SequenceEquality (sequence_equal)
