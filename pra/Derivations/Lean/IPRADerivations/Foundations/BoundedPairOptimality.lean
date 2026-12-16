import IPRADerivations.Foundations.BoundedScoreOptimality
import IPRADerivations.Foundations.BoundedRowPairs

/-! # Certify the two searches by comparisons with eligible competitors -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedSyntax

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {Δ : List (Fm PTm (n+1))} {A B : BFm (n+2)} {K : PTm 2}
variable {N x : PTm n} {s : PTm (n+1)}

theorem swap_shift (s : PTm (n+1)) :
    Syn.subst swapPair (Syn.shift s) = Syn.subst holdSecond s := by
  simp only [Syn.shift,swapPair,Syn.subst_subst,Syn.subst_var,Fin.cons_succ]

theorem swap_hold (s : PTm (n+1)) :
    Syn.subst swapPair (Syn.subst holdSecond s) = Syn.shift s := by
  rw [← swap_shift,Syn.subst_subst,swapPair_twice,Syn.subst_id]

theorem swap_outer (x : PTm n) :
    Syn.subst swapPair (Syn.shift (Syn.shift x)) = Syn.shift (Syn.shift x) := by
  rw [swap_shift,holdSecond,BoundedFormulas.subst_up_shift']
  rfl

theorem preferred_of_bounds
    (forward : Δ ⊢[PRAAx] onRows K (Syn.shift N) (Syn.shift x)
      (formula A ⟶ le (Syn.shift s) (Syn.subst holdSecond s)))
    (backward : Δ ⊢[PRAAx] onRows K (Syn.shift N) (Syn.shift x)
      ((formula B).subst swapPair ⟶ le (Syn.shift s) (Syn.subst holdSecond s))) :
    Δ ⊢[PRAAx] preferred A B K N x s := by
  refine .andI (minScore_eq_cap ?_) (minScore_eq_cap ?_)
  · refine .allI (.impI (.impI ?_))
    exact ((forward.allOpen.wk2.impE Prf.hyp1).impE Prf.hyp0.andE₁).impE Prf.hyp0.andE₂
  · rw [formula_subst,swap_shift]
    simp only [formula,enabled,Fm.subst_and,subst_neg,Fm.subst_eq,subst_inst2,
      Syn.subst_var,swap_outer,PTm.subst_zero]
    refine .allI (.impI (.impI ?_))
    exact ((backward.allOpen.wk2.impE Prf.hyp1).impE Prf.hyp0.andE₁).impE Prf.hyp0.andE₂

#print axioms preferred_of_bounds

end LeanProofs.IPRA.Foundations.BoundedSyntax
