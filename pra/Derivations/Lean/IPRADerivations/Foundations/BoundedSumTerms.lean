import IPRADerivations.Foundations.BoundedInverseTerms
import IPRADerivations.Core.SumTactics

/-! # Comparing bounded sums at terms in the original context

A termwise equality below the bound suffices to replace the summand.
A termwise zero test on the final interval lets us drop that interval. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedSumTerms

open_ipra
open BoundedSyntax (all_of_term_implications formula)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem sum_congr_of_terms (f g : PTm 2) (x y N : PTm n)
    (h : ∀ i : PTm n, Γ ⊢[PRAAx] lt i N ⟶ (inst2 f i x ≐ inst2 g i y)) :
    Γ ⊢[PRAAx] ap2 (sumF f) N x ≐ ap2 (sumF g) N y := by
  refine sum_congr_bounded f g x y N ?_
  refine all_of_term_implications
    (.eq (inst2 f (var 0) (Syn.shift x)) (inst2 g (var 0) (Syn.shift y))) N ?_
  intro i
  simpa only [formula,Fm.subst_eq,subst_inst2,Syn.subst_var,Syn.inst_zero,
    Syn.subst_inst_shift] using h i

theorem sum_cut_of_terms (g : PTm 2) {M N x : PTm n} (hMN : Γ ⊢[PRAAx] le M N)
    (hz : ∀ i : PTm n, Γ ⊢[PRAAx] lt i (monus N M) ⟶ (inst2 g (M + i) x ≐ zero)) :
    Γ ⊢[PRAAx] ap2 (sumF g) N x ≐ ap2 (sumF g) M x := by
  refine SumTactics.sum_cut_at_bounded g hMN ?_
  refine all_of_term_implications
    (.eq (inst2 g (Syn.shift M + var 0) (Syn.shift x)) zero) (monus N M) ?_
  intro i
  simpa only [formula,Fm.subst_eq,subst_inst2,PTm.subst_add,Syn.subst_var,Syn.inst_zero,
    Syn.subst_inst_shift,ConciseIPRA.PTm.subst_zero] using hz i

#print axioms sum_congr_of_terms
#print axioms sum_cut_of_terms

end LeanProofs.IPRA.Foundations.BoundedSumTerms
