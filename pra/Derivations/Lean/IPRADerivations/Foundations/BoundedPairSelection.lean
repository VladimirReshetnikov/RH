import IPRADerivations.Foundations.BoundedScoreSearch

/-! # Minimum scores along the two coordinates of a bounded relation

The forward search varies the first variable and the reverse search
varies the second. Both leave the remaining parameters in order. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.BoundedSyntax

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm (n+2))}

def holdSecond : Fin (n+1) → PTm (n+2) := Syn.up (fun i : Fin n => var i.succ)

def swapPair : Fin (n+2) → PTm (n+2) := Fin.cons (var 1) holdSecond

theorem swapPair_twice :
    (fun i : Fin (n+2) => Syn.subst swapPair (swapPair i)) = var := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i => cases i using Fin.cases <;> rfl

theorem minScore_subst {k m : ℕ} (A : BFm (n+1)) (score : PTm (n+1)) (N : PTm n)
    (cap : PTm m) (xs : Fin n → PTm m) (σ : Fin m → PTm k) :
    Syn.subst σ (minScore A score N cap xs) =
      minScore A score N (Syn.subst σ cap) (fun i => Syn.subst σ (xs i)) := by
  simp only [minScore,leastAt,BoundedReflection.wit,Search.mu,subst_ap2,subst_pack]

def forwardMin (A : BFm (n+2)) (score : PTm (n+2)) (N : PTm n) (cap : PTm (n+1)) :=
  minScore A score (Syn.shift N) cap var

def reverseMin (A : BFm (n+2)) (score : PTm (n+2)) (N : PTm n) (cap : PTm (n+1)) :=
  forwardMin (A.subst swapPair) (Syn.subst swapPair score) N cap

theorem forwardMin_bound {Δ : List (Fm PTm (n+1))}
    (A : BFm (n+2)) (score : PTm (n+2)) (N : PTm n) (cap : PTm (n+1)) :
    Δ ⊢[PRAAx] le (forwardMin A score N cap) cap :=
  minScore_bound A score (Syn.shift N) cap var

theorem reverseMin_bound {Δ : List (Fm PTm (n+1))}
    (A : BFm (n+2)) (score : PTm (n+2)) (N : PTm n) (cap : PTm (n+1)) :
    Δ ⊢[PRAAx] le (reverseMin A score N cap) cap :=
  forwardMin_bound _ _ N cap

theorem forwardMin_le (A : BFm (n+2)) (score : PTm (n+2)) (N : PTm n) (cap : PTm (n+1))
    (hj : Γ ⊢[PRAAx] lt (var 0) (Syn.shift (Syn.shift N))) (ok : Γ ⊢[PRAAx] formula A) :
    Γ ⊢[PRAAx] le (Syn.shift (forwardMin A score N cap)) score := by
  let xs : Fin (n+1) → PTm (n+2) := fun i => var i.succ
  have id : Fin.cons (var 0) xs = var := by
    funext i
    cases i using Fin.cases <;> rfl
  have e : Γ ⊢[PRAAx] (formula A).subst (Fin.cons (var 0) xs) := by
    rw [id,Fm.subst_id]
    exact ok
  have h := minScore_le A score (Syn.shift N) (Syn.shift cap) xs hj e
  rw [id,Syn.subst_id] at h
  change Γ ⊢[PRAAx] le (Syn.subst xs (minScore A score (Syn.shift N) cap var)) score
  rw [minScore_subst]
  exact h

theorem reverseMin_le (A : BFm (n+2)) (score : PTm (n+2)) (N : PTm n) (cap : PTm (n+1))
    (hi : Γ ⊢[PRAAx] lt (var 1) (Syn.shift (Syn.shift N))) (ok : Γ ⊢[PRAAx] formula A) :
    Γ ⊢[PRAAx] le (Syn.subst holdSecond (reverseMin A score N cap)) score := by
  have e : Γ ⊢[PRAAx] (formula (A.subst swapPair)).subst swapPair := by
    rw [formula_subst,Fm.subst_subst,swapPair_twice,Fm.subst_id]
    exact ok
  have bound : Γ ⊢[PRAAx] lt (var 1) (Syn.subst holdSecond (Syn.shift N)) := by
    rw [holdSecond,BoundedFormulas.subst_up_shift']
    exact hi
  have h := minScore_le (A.subst swapPair) (Syn.subst swapPair score) (Syn.shift N)
    (Syn.subst holdSecond cap) holdSecond bound e
  change Γ ⊢[PRAAx] le _ (Syn.subst swapPair (Syn.subst swapPair score)) at h
  rw [Syn.subst_subst,swapPair_twice,Syn.subst_id] at h
  rw [reverseMin,forwardMin,minScore_subst]
  exact h

#print axioms forwardMin_le
#print axioms reverseMin_le
#print axioms forwardMin_bound
#print axioms reverseMin_bound

end LeanProofs.IPRA.Foundations.BoundedSyntax
