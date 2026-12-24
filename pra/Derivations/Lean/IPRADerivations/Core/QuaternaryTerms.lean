import IPRADerivations.Core.MultiSums

/-! # Instantiating a term at three indices and a parameter -/

set_option autoImplicit false

namespace LeanProofs.IPRA

open LeanProofs.ConciseIPRA
open Syn
open scoped Fm

variable {n m : ℕ} {Γ : List (Fm PTm n)}

def inst4 (body : PTm 4) (i j k z : PTm n) : PTm n :=
  Syn.subst ![i,j,k,z] body

@[simp] theorem subst_inst4 (σ : Fin n → PTm m) (body : PTm 4) (i j k z : PTm n) :
    Syn.subst σ (inst4 body i j k z) =
      inst4 body (Syn.subst σ i) (Syn.subst σ j) (Syn.subst σ k) (Syn.subst σ z) := by
  simp only [inst4,Syn.subst_subst,subst_vecCons,subst_vecEmpty]

theorem congrInst4 (body : PTm 4) {i i' j j' k k' z z' : PTm n}
    (a : Γ ⊢[PRAAx] i ≐ i') (b : Γ ⊢[PRAAx] j ≐ j')
    (c : Γ ⊢[PRAAx] k ≐ k') (d : Γ ⊢[PRAAx] z ≐ z') :
    Γ ⊢[PRAAx] inst4 body i j k z ≐ inst4 body i' j' k' z' :=
  Prf.eqCongr body fun r => by fin_cases r <;> assumption

#print axioms subst_inst4
#print axioms congrInst4

end LeanProofs.IPRA
