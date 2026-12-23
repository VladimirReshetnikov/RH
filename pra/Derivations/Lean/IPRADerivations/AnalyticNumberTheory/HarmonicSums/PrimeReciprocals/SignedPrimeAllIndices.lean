import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SignedPrimeSpecialization
import IPRADerivations.Foundations.GeneratedModels.Membership
import IPRADerivations.Foundations.MaximalContexts.Instances

/-! # A single formula for the indexed context

Test every code whose second projection is the original parameter and
whose first projection is below the bound. This also covers codes outside
the image of the pairing function. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory all_iff mem_imp_iff)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)

variable {Γ : List (Fm PTm 1)} {m : PTm 1} {A : Fm PTm 1}

def allIndices (m : PTm 1) (A : Fm PTm 1) : Fm PTm 1 :=
  Fm.all ((sndT (var 0) ≐ var 1) ⟶ lt (fstT (var 0)) (Syn.shift m) ⟶
    A.subst fun _ => var 0)

theorem of_allIndices (h : Γ ⊢[PRAAx] allIndices m A) :
    indexed Γ m ⊢[PRAAx] A := by
  have t := at_index m h
  rw [allIndices,Fm.subst_all] at t
  have u := t.allE (var 0)
  have id₁ : (fun _ : Fin 1 => (var 0 : PTm 1)) = var := by
    funext i
    fin_cases i
    rfl
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_sndT,subst_fstT,Syn.subst_var,
    Syn.up_zero,Syn.up_one,Syn.subst_up_shift,Syn.inst_zero,Syn.subst_inst_shift,
    Fm.subst_subst,id₁,Fm.subst_id] at u
  exact (u.impE (.eqRefl _)).impE (index_lt m)

theorem mem_allIndices_iff {M : PRAModel} {x : M.V} (g : Generated M x) :
    allIndices m A ∈ theory M x ↔
      ∀ t : PTm 1, (sndT t ≐ var 0) ∈ theory M x → lt (fstT t) m ∈ theory M x →
        A.subst (fun _ => t) ∈ theory M x := by
  rw [allIndices,all_iff g]
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_sndT,subst_fstT,Syn.subst_var,
    Syn.inst_zero,Syn.inst_one,Syn.subst_inst_shift,Fm.subst_subst,mem_imp_iff]

#print axioms of_allIndices
#print axioms mem_allIndices_iff

end LeanProofs.IPRA.AnalyticNumberTheory.SignedPrimeHeight
