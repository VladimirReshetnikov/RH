import IPRADerivations.Foundations.BoundedSyntaxSearch

/-! # Minimum score on a bounded definable set

Search the scores below a cap for one attained by an admissible index.
The cap is returned if no such score occurs. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedSyntax

open_ipra

variable {n m : ℕ} {Γ : List (Fm PTm m)}

def scoreOccurs (A : BFm (n+1)) (score : PTm (n+1)) (N : PTm n) : BFm (n+1) :=
  let lift := Syn.up (fun i : Fin n => (var i.succ : PTm (n+1)))
  .ex (Syn.shift N) (.and (A.subst lift) (.eq (Syn.subst lift score) (var 1)))

def minScore (A : BFm (n+1)) (score : PTm (n+1)) (N : PTm n) (cap : PTm m)
    (xs : Fin n → PTm m) :=
  leastAt (scoreOccurs A score N) cap xs

theorem scoreOccurs_at (A : BFm (n+1)) (score : PTm (n+1)) (N : PTm n)
    (t : PTm m) (xs : Fin n → PTm m) :
    (formula (scoreOccurs A score N)).subst (Fin.cons t xs) =
      Fm.ex (lt (var 0) (Syn.shift (Syn.subst xs N)) ⋏
        (formula A).subst (Syn.up xs) ⋏ Syn.subst (Syn.up xs) score ≐ Syn.shift t) := by
  have e : (fun i => Syn.subst (Syn.up (Fin.cons t xs))
      (Syn.up (fun j : Fin n => (var j.succ : PTm (n+1))) i)) = Syn.up xs := by
    funext i
    cases i using Fin.cases <;> simp [Syn.shift]
  simp only [scoreOccurs,formula,formula_subst,Fm.subst_ex,Fm.subst_and,Fm.subst_eq,
    subst_lt,Syn.subst_var,Syn.up_zero,BoundedFormulas.subst_up_shift',Fm.subst_subst,
    Syn.subst_subst,e]
  simp [Syn.subst_shift]

theorem minScore_le (A : BFm (n+1)) (score : PTm (n+1)) (N : PTm n) (cap : PTm m)
    (xs : Fin n → PTm m) {j : PTm m} (hj : Γ ⊢[PRAAx] lt j (Syn.subst xs N))
    (ok : Γ ⊢[PRAAx] (formula A).subst (Fin.cons j xs)) :
    Γ ⊢[PRAAx] le (minScore A score N cap xs) (Syn.subst (Fin.cons j xs) score) := by
  apply leastAt_le
  rw [scoreOccurs_at]
  refine .exI j ?_
  have e : (fun i => Syn.subst (Syn.inst j) (Syn.up xs i)) = Fin.cons j xs := by
    funext i
    cases i using Fin.cases <;> simp
  simp only [Fm.subst_and,Fm.subst_eq,subst_lt,Syn.subst_var,Syn.inst_zero,
    Syn.subst_inst_shift,Fm.subst_subst,Syn.subst_subst,e]
  exact .andI hj (.andI ok (.eqRefl _))

theorem minScore_bound (A : BFm (n+1)) (score : PTm (n+1)) (N : PTm n) (cap : PTm m)
    (xs : Fin n → PTm m) : Γ ⊢[PRAAx] le (minScore A score N cap xs) cap :=
  leastAt_bound (scoreOccurs A score N) cap xs

theorem minScore_hit (A : BFm (n+1)) (score : PTm (n+1)) (N : PTm n) (cap : PTm m)
    (xs : Fin n → PTm m) (ok : Γ ⊢[PRAAx] lt (minScore A score N cap xs) cap) :
    Γ ⊢[PRAAx] (formula (scoreOccurs A score N)).subst (Fin.cons (minScore A score N cap xs) xs) :=
  leastAt_hit (scoreOccurs A score N) cap xs ok

#print axioms minScore_le
#print axioms minScore_bound
#print axioms minScore_hit

end LeanProofs.IPRA.Foundations.BoundedSyntax
