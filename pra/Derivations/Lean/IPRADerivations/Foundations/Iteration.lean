import IPRADerivations.Core.CommonLemmas
import IPRADerivations.Foundations.TraceInvariant

/-! # Reading and shifting a run with a fixed parameter

The run from `TraceInvariant` gives the primitive recursion. The paired
input to `orbit` stores the initial state and the unchanged parameter. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.Iteration

open_ipra
open TraceInvariant (run runF run_zero run_succ run_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

@[simp] theorem subst_run {m : ℕ} (σ : Fin n → PTm m) (f : PTm 2) (t A x : PTm n) :
    Syn.subst σ (run f t A x) = run f (Syn.subst σ t) (Syn.subst σ A) (Syn.subst σ x) := by
  simp only [run,subst_ap2,subst_pairT]

theorem run_start (f : PTm 2) (t A x : PTm n) :
    Γ ⊢[PRAAx] run f (succ t) A x ≐ run f t (inst2 f A x) x := by
  have index : Γ ⊢[PRAAx] succ t ≐ one + t := by ipra_ring
  have first := (run_succ (Γ := Γ) f zero A x).eqTrans
    (congrInst2 f (run_zero f A x) (.eqRefl _))
  refine (congrAp2 _ index (.eqRefl _)).eqTrans ((run_add f one t A x).eqTrans ?_)
  exact congrAp2 _ (.eqRefl _) (Common.congrPairT first (.eqRefl _))

def orbit (f : PTm 2) : PTm 2 := ap2 (runF f) (var 0) (var 1)

theorem orbit_at (f : PTm 2) (i A x : PTm n) :
    Γ ⊢[PRAAx] inst2 (orbit f) i (pairT A x) ≐ run f i A x := by
  simp only [inst2,orbit,subst_ap2,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  exact .eqRefl _

#print axioms subst_run
#print axioms run_start
#print axioms orbit_at

end LeanProofs.IPRA.Foundations.Iteration
