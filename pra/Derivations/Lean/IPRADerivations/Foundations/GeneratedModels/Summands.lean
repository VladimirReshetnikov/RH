import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.Foundations.GeneratedModels.TermInduction

/-! Nonzero terms in a pointed arithmetic model. Bounded search names
a nonzero summand even when the point does not generate the model. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Foundations.GeneratedModels

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V}

theorem summand (f : PTm 2) (N y : PTm 1)
    (h : (ap2 (sumF f) N y ≐ zero) ∉ theory M x) :
    ∃ i : PTm 1, lt i N ∈ theory M x ∧ (inst2 f i y ≐ zero) ∉ theory M x := by
  have hit := (TermHull.counterexample_iff M x (inst2 f (var 0) (Syn.shift y) ≐ zero)
    trivial N).mp fun each => h (of_derivation (ipra_uses [each]) (sum_zero_of_bounded f y N Prf.hyp0))
  simpa only [Fm.subst_eq, subst_inst2, Syn.subst_var, Syn.inst_zero,
    Syn.subst_inst_shift, ConciseIPRA.PTm.subst_zero] using hit

theorem factors {A B : PTm 1} (h : (A*B ≐ zero) ∉ theory M x) :
    (A ≐ zero) ∉ theory M x ∧ (B ≐ zero) ∉ theory M x :=
  ⟨fun e => h (of_derivation (ipra_uses [e]) (mul_eq_zero_of_left Prf.hyp0)),
   fun e => h (of_derivation (ipra_uses [e]) (mul_eq_zero_of_right Prf.hyp0))⟩

theorem parts {A B : PTm 1} (h : (A+B ≐ zero) ∉ theory M x) :
    (A ≐ zero) ∉ theory M x ∨ (B ≐ zero) ∉ theory M x := by
  by_contra! empty
  exact h (of_derivation (ipra_uses [empty.1, empty.2])
    ((congrAdd Prf.hyp0 Prf.hyp1).eqTrans (zero_add _)))

theorem read_at {A B : PTm 1} (h : (A ≐ zero) ∉ theory M x)
    (e : ([] : List (Fm PTm 1)) ⊢[PRAAx] A ≐ B) :
    (B ≐ zero) ∉ theory M x :=
  fun b => h (of_derivation (ipra_uses [b]) (e.wk.eqTrans Prf.hyp0))

#print axioms summand
#print axioms factors
#print axioms parts
#print axioms read_at

end LeanProofs.IPRA.Foundations.GeneratedModels
