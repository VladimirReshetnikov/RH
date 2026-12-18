import IPRADerivations.Foundations.BoundedReflection
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.EvalTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.OrderTactics

/-! # Quantifier-free reflection of a unique bounded witness

A bounded search provides the candidate. A second bounded test rules
out hits away from that candidate. This lets uniqueness travel through
quantifier-free induction even as the search bound changes. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedSingleton

open_ipra exports
open LeanProofs.IPRA.Foundations.BoundedReflection
  (wit exB ex_intro ex_elim allB all_elim all_intro one_ne_zero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {f : PTm 2} {N x i a : PTm n}

private def guardBody (f : PTm 2) : PTm 2 :=
  eqb (inst2 f (var 0) (fstT (var 1))) zero + eqb (var 0) (sndT (var 1))

private theorem guard_at (f : PTm 2) (i x a : PTm n) :
    Γ ⊢[PRAAx] inst2 (guardBody f) i (pairT x a) ≐
      eqb (inst2 f i x) zero + eqb i a := by
  ipra_eval [guardBody,subst_inst2]
  exact congrAdd (Common.congrEqb (congrInst2 f (.eqRefl _) (fst_pair _ _)) (.eqRefl _)) (.eqRefl _)

def single (f : PTm 2) (N x : PTm n) :=
  exB f N x ≐ one ⋏ allB (guardBody f) N (pairT x (wit f N x)) ≐ one

def onlyAt (f : PTm 2) (N x a : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶ neg (inst2 f (var 0) (Syn.shift x) ≐ zero) ⟶
    var 0 ≐ Syn.shift a)

ipra_subst single [exB,allB,wit,Search.mu]
ipra_subst onlyAt [Syn.shift_subst,Syn.subst_shift,subst_inst2]

theorem hit (h : Γ ⊢[PRAAx] single f N x) :
    Γ ⊢[PRAAx] lt (wit f N x) N ⋏ neg (inst2 f (wit f N x) x ≐ zero) :=
  ex_elim _ h.andE₁

theorem unique (h : Γ ⊢[PRAAx] single f N x) (hi : Γ ⊢[PRAAx] lt i N)
    (e : Γ ⊢[PRAAx] neg (inst2 f i x ≐ zero)) : Γ ⊢[PRAAx] i ≐ wit f N x := by
  have a := all_elim _ h.andE₂ hi
  refine .orE (eq_or_ne i (wit f N x)) .hyp0 (.botE _ (a.wk.impE ?_))
  exact (guard_at _ _ _ _).eqTrans ((congrAdd (eqb_of_ne e.wk) (eqb_of_ne .hyp0)).eqTrans (IPRA.zero_add _))

theorem onlyAt_elim (h : Γ ⊢[PRAAx] onlyAt f N x a) (hi : Γ ⊢[PRAAx] lt i N)
    (e : Γ ⊢[PRAAx] neg (inst2 f i x ≐ zero)) : Γ ⊢[PRAAx] i ≐ a := by
  ipra_elim h at i with [hi,e] using [onlyAt,subst_inst2]

theorem intro (ha : Γ ⊢[PRAAx] lt a N) (e : Γ ⊢[PRAAx] neg (inst2 f a x ≐ zero))
    (h : Γ ⊢[PRAAx] onlyAt f N x a) : Γ ⊢[PRAAx] single f N x := by
  have b := ex_intro f e ha
  have s := ex_elim f b
  have w := onlyAt_elim h s.andE₁ s.andE₂
  refine .andI b (all_intro _ ?_)
  ipra_enter [hi] with [h,w] using [subst_onlyAt,wit,Search.mu]
  ipra_rw [guard_at,w]
  ipra_cases (eq_or_ne (inst2 f (var 0) (Syn.shift x)) zero) as [z,nz] with [h,hi]
  · ipra_rw [eqb_of_eq z]
    exact OrderTactics.ne_zero_of_one_le (le_add_right _ _)
  ipra_rw [eqb_of_eq (onlyAt_elim h hi nz)]
  exact OrderTactics.ne_zero_of_one_le (le_add_left _ _)

#print axioms hit
#print axioms unique
#print axioms intro

end LeanProofs.IPRA.Foundations.BoundedSingleton
