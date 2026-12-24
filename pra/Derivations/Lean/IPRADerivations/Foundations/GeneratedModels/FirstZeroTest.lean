import IPRADerivations.Core.MultiSums
import IPRADerivations.Core.SearchParameters
import IPRADerivations.Foundations.GeneratedModels.Membership

/-! # Testing a prefix by bounded search for the first zero

The search returns the endpoint J when no zero occurs before J.
If a prefix fails, the search term itself names a counterexample. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstZeroTest

open_ipra
open ModelCompleteness (PRAModel)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def first (T : PTm 3) (J l y : PTm n) := Search.Finite.mu T J ![l, y]

@[simp] theorem subst_first {m : ℕ} (σ : Fin n → PTm m) (T : PTm 3) (J l y : PTm n) :
    Syn.subst σ (first T J l y) = first T (Syn.subst σ J) (Syn.subst σ l) (Syn.subst σ y) := by
  simp only [first, Search.Finite.subst_mu, subst_vecCons, subst_vecEmpty]

private theorem apply_at (T : PTm 3) (i l y : PTm n) :
    Search.Finite.applyBody T i ![l, y] = inst3 T i l y := by
  unfold Search.Finite.applyBody inst3
  exact congrArg (fun σ : Fin 3 → PTm n => Syn.subst σ T) (by funext j; fin_cases j <;> rfl)

theorem first_spec (T : PTm 3) (J l y i : PTm n) :
    Γ ⊢[PRAAx] le (first T J l y) J ⋏
      (lt (first T J l y) J ⟶ inst3 T (first T J l y) l y ≐ zero) ⋏
      (lt i (first T J l y) ⟶ neg (inst3 T i l y ≐ zero)) := by
  simpa only [first, apply_at] using Search.Finite.search_spec (Γ := Γ) T J i ![l, y]

theorem first_iff {M : PRAModel} {x : M.V} {T : PTm 3} {J l y t : PTm 1}
    (ht : le t J ∈ theory M x) :
    le t (first T J l y) ∈ theory M x ↔
      ∀ i, lt i t ∈ theory M x → (inst3 T i l y ≐ zero) ∉ theory M x := by
  constructor
  · intro bound i hi
    apply mem_neg_iff.mp
    ipra_derive [hi, bound]
    exact (first_spec T J l y i).andE₂.andE₂.impE (lt_of_lt_of_le hi bound)
  · intro none
    have cases : (lt (first T J l y) t ⋎ le t (first T J l y)) ∈ theory M x := by
      ipra_derive []
      exact lt_or_le _ _
    rcases mem_or_iff.mp cases with hit | bound
    · exfalso
      apply none _ hit
      ipra_derive [hit, ht]
      exact (first_spec T J l y zero).andE₂.andE₁.impE (lt_of_lt_of_le hit ht)
    · exact bound

#print axioms subst_first
#print axioms first_spec
#print axioms first_iff

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstZeroTest
