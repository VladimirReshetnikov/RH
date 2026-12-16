import IPRADerivations.Foundations.BoundedSyntax

/-! # Least witness search for arity-indexed bounded formulas

Search the first variable, leaving every other variable as a parameter.
If the search finds no witness below N, it returns N. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedSyntax

open_ipra
open BoundedFormulas (body inst2_body)
open BoundedReflection (wit nB inst2_nB ex_least ne_of_compl)
open LeanProofs.IPRA.Search (search_spec)

variable {n m : ℕ} {Γ : List (Fm PTm m)}

def leastAt (A : BFm (n+1)) (N : PTm m) (xs : Fin n → PTm m) :=
  wit (body (compile A (projections (n+1)))) N (pack xs)

theorem leastAt_le (A : BFm (n+1)) (N : PTm m) (xs : Fin n → PTm m) {j : PTm m}
    (hit : Γ ⊢[PRAAx] (formula A).subst (Fin.cons j xs)) :
    Γ ⊢[PRAAx] le (leastAt A N xs) j := by
  refine .orE (lt_or_le j (leastAt A N xs)) ?_ Prf.hyp0
  have miss := ex_least (Γ := lt j (leastAt A N xs) :: Γ) (body (compile A (projections (n+1))))
    (N := N) (x := pack xs) (j := j) Prf.hyp0
  rw [inst2_body] at miss
  exact .botE _ (.impE ((bit_zero_iff A (Fin.cons j xs)).iffMp miss) hit.wk)

theorem leastAt_bound (A : BFm (n+1)) (N : PTm m) (xs : Fin n → PTm m) :
    Γ ⊢[PRAAx] le (leastAt A N xs) N :=
  (search_spec (f := nB (body (compile A (projections (n+1))))) N zero
    (pack xs)).andE₁

theorem leastAt_hit (A : BFm (n+1)) (N : PTm m) (xs : Fin n → PTm m) (ok : Γ ⊢[PRAAx] lt (leastAt A N xs) N) :
    Γ ⊢[PRAAx] (formula A).subst (Fin.cons (leastAt A N xs) xs) := by
  have found := (search_spec (Γ := Γ) (f := nB (body (compile A (projections (n+1))))) N zero
    (pack xs)).andE₂.andE₁.impE ok
  rw [inst2_nB,inst2_body] at found
  apply (bounded_reflection A (Fin.cons (leastAt A N xs) xs)).iffMp
  exact .orE (bit_cases A (Fin.cons (leastAt A N xs) xs)) (.botE _ (.impE (ne_of_compl found).wk Prf.hyp0)) Prf.hyp0

#print axioms leastAt_le
#print axioms leastAt_bound
#print axioms leastAt_hit

end LeanProofs.IPRA.Foundations.BoundedSyntax
