import IPRADerivations.Foundations.BoundedInverse
import IPRADerivations.Foundations.MaximalContexts.Search

/-! # Counting intervals by inverse maps checked at terms

Bounded search names a counterexample whenever a bounded universal
fails. Thus a range bound and a left inverse can be checked at terms
in the original variable context, including at nonstandard bounds. -/

set_option autoImplicit false
set_option maxRecDepth 8000

namespace LeanProofs.IPRA.Foundations

open_ipra
open BoundedSyntax (BFm formula bit)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem BoundedSyntax.all_of_term_implications (A : BFm (n+1)) (M : PTm n)
    (h : ∀ i : PTm n, Γ ⊢[PRAAx] lt i M ⟶ (formula A).subst (Syn.inst i)) :
    Γ ⊢[PRAAx] formula (.all M A) := by
  let i := Search.Finite.mu (bit A var) M var
  refine .orE (MaximalContexts.search_cases A M) Prf.hyp0 ?_
  exact .botE _ (Prf.impE (Prf.andE₂ Prf.hyp0) ((h i).wk.impE (Prf.andE₁ Prf.hyp0)))

namespace BoundedInverse

theorem retraction_of_terms (f g : PTm 2) (M N x y : PTm n)
    (h : ∀ i : PTm n, Γ ⊢[PRAAx] lt i M ⟶
      lt (inst2 f i x) N ⋏ (inst2 g (inst2 f i x) y ≐ i)) :
    Γ ⊢[PRAAx] boundedInto f M N x ⋏ boundedLeftInv f g M x y := by
  let j := inst2 f (var 0) (Syn.shift x)
  let A : BFm (n+1) := .and (.lt j (Syn.shift N)) (.eq (inst2 g j (Syn.shift y)) (var 0))
  have rows : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      lt j (Syn.shift N) ⋏ (inst2 g j (Syn.shift y) ≐ var 0)) := by
    refine BoundedSyntax.all_of_term_implications A M ?_
    intro i
    change Γ ⊢[PRAAx] lt i M ⟶
      (lt j (Syn.shift N) ⋏ (inst2 g j (Syn.shift y) ≐ var 0)).subst (Syn.inst i)
    simpa only [j,Fm.subst_and,Fm.subst_eq,subst_lt,subst_inst2,Syn.subst_var,
      Syn.inst_zero,Syn.subst_inst_shift] using h i
  exact .andI (.allImpI rows.allImpOpen.andE₁) (.allImpI rows.allImpOpen.andE₂)

theorem card_le_of_terms (f g : PTm 2) (M N x y : PTm n)
    (h : ∀ i : PTm n, Γ ⊢[PRAAx] lt i M ⟶
      lt (inst2 f i x) N ⋏ (inst2 g (inst2 f i x) y ≐ i)) :
    Γ ⊢[PRAAx] le M N := by
  have p := retraction_of_terms f g M N x y h
  exact bounded_injection_le f M N x p.andE₁ (bounded_injective_of_left_inv f g M x y p.andE₂)

theorem card_eq_of_terms (f g : PTm 2) (M N x y : PTm n)
    (hf : ∀ i : PTm n, Γ ⊢[PRAAx] lt i M ⟶
      lt (inst2 f i x) N ⋏ (inst2 g (inst2 f i x) y ≐ i))
    (hg : ∀ j : PTm n, Γ ⊢[PRAAx] lt j N ⟶
      lt (inst2 g j y) M ⋏ (inst2 f (inst2 g j y) x ≐ j)) :
    Γ ⊢[PRAAx] M ≐ N :=
  le_antisymm (card_le_of_terms f g M N x y hf) (card_le_of_terms g f N M y x hg)

#print axioms BoundedSyntax.all_of_term_implications
#print axioms retraction_of_terms
#print axioms card_le_of_terms
#print axioms card_eq_of_terms

end BoundedInverse
end LeanProofs.IPRA.Foundations
