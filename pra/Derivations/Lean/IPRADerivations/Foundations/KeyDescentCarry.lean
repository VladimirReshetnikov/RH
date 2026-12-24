import IPRADerivations.Core.MultiSums
import IPRADerivations.Foundations.KeyDescent

/-! # Carrying a value down a path of keys

Each step reads the current value, the index before the jump and a
fixed parameter. The index evolves independently of the value. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.KeyDescent

open_ipra
open TraceInvariant (run run_zero run_succ)
open Iteration (subst_run)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def paired (f : PTm 2) (fwd : PTm 3) : PTm 2 :=
  pairT (inst3 fwd (fstT (var 0)) (sndT (var 0)) (var 1))
    (inst2 (step f) (sndT (var 0)) (var 1))

def carry (f : PTm 2) (fwd : PTm 3) (t v I x : PTm n) :=
  fstT (run (paired f fwd) t (pairT v I) x)

ipra_subst carry [subst_fstT,subst_run,subst_pairT]

private theorem paired_succ (f : PTm 2) (fwd : PTm 3) (t v I x : PTm n) :
    let s := run (paired f fwd) t (pairT v I) x
    Γ ⊢[PRAAx] run (paired f fwd) (succ t) (pairT v I) x ≐
      pairT (inst3 fwd (fstT s) (sndT s) x) (inst2 (step f) (sndT s) x) := by
  intro s
  refine (run_succ (paired f fwd) t (pairT v I) x).eqTrans ?_
  change Γ ⊢[PRAAx] Syn.subst ![s,x] (paired f fwd) ≐ _
  simp only [paired,subst_pairT,subst_inst3,subst_inst2,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

private theorem paired_index (f : PTm 2) (fwd : PTm 3) (t v I x : PTm n) :
    Γ ⊢[PRAAx] sndT (run (paired f fwd) t (pairT v I) x) ≐ index f t I x := by
  ipra_induct t using [subst_sndT,subst_run,subst_pairT,subst_index]
  · exact ((congrSnd (run_zero (paired f fwd) (pairT v I) x)).eqTrans
      (snd_pair v I)).eqTrans (index_zero f I x).eqSymm
  · ipra_step [ih] using [subst_sndT,subst_run,subst_pairT,subst_index]
    exact ((congrSnd (paired_succ f fwd _ _ _ _)).eqTrans (snd_pair _ _)).eqTrans
      ((congrInst2 (step f) ih (.eqRefl _)).eqTrans (run_succ (step f) _ _ _).eqSymm)

theorem carry_zero (f : PTm 2) (fwd : PTm 3) (v I x : PTm n) :
    Γ ⊢[PRAAx] carry f fwd zero v I x ≐ v :=
  (congrFst (run_zero (paired f fwd) (pairT v I) x)).eqTrans (fst_pair v I)

theorem carry_succ (f : PTm 2) (fwd : PTm 3) (t v I x : PTm n) :
    Γ ⊢[PRAAx] carry f fwd (succ t) v I x ≐
      inst3 fwd (carry f fwd t v I x) (index f t I x) x :=
  ((congrFst (paired_succ f fwd t v I x)).eqTrans (fst_pair _ _)).eqTrans
    (congrInst3 fwd (.eqRefl _) (paired_index f fwd t v I x) (.eqRefl x))

#print axioms subst_carry
#print axioms carry_zero
#print axioms carry_succ

end LeanProofs.IPRA.Foundations.KeyDescent
