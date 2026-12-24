import IPRADerivations.Core.SumTactics
import IPRADerivations.Foundations.BoundedInductTactic

/-! # Relative loss in a finite product

Each smaller factor b retains at least 1−c/K of the corresponding
factor a. For the product one may add all the individual losses c/K.
This also works with zero factors and with charges exceeding K. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.ProductLoss

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {K : PTm n}

private theorem step {P Q C a b c : PTm n}
    (h : Γ ⊢[PRAAx] le (K*P) (K*Q + P*C))
    (entry : Γ ⊢[PRAAx] le b a ⋏ le (K*a) (K*b + a*c)) :
    Γ ⊢[PRAAx] le (K*(P*a)) (K*(Q*b) + P*a*(C+c)) := by
  ipra_le 𝔞 b * sl h + 𝔞 P * (sl entry.andE₂ + 𝔞 C * sl entry.andE₁)

variable (A B C : PTm 2) (N z y : PTm n)

def localBounds (K : PTm n) : Fm PTm n :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    le (inst2 B (var 0) (Syn.shift z)) (inst2 A (var 0) (Syn.shift z)) ⋏
    le (Syn.shift K * inst2 A (var 0) (Syn.shift z))
      (Syn.shift K * inst2 B (var 0) (Syn.shift z) +
       inst2 A (var 0) (Syn.shift z) * inst2 C (var 0) (Syn.shift y)))

theorem total (rows : Γ ⊢[PRAAx] localBounds A B C N z y K) :
    Γ ⊢[PRAAx] le (K * ap2 (prodF A) N z)
      (K * ap2 (prodF B) N z + ap2 (prodF A) N z * ap2 (sumF C) N y) := by
  unfold localBounds at rows
  ipra_binduct_upto N
  · ipra_rw* [prod_zero,sum_zero]
    ipra_le!
  · ipra_step [ih,hi]
    ipra_rw* [prod_succ',sum_succ']
    exact step ih (rows.allOpen.wk2.impE hi)

theorem half (pos : Γ ⊢[PRAAx] le one K)
    (budget : Γ ⊢[PRAAx] le (two * ap2 (sumF C) N y) K)
    (rows : Γ ⊢[PRAAx] localBounds A B C N z y K) :
    Γ ⊢[PRAAx] le (ap2 (prodF A) N z) (two * ap2 (prodF B) N z) := by
  apply Common.mul_cancel_le pos
  have h := total A B C N z y rows
  ipra_le 2 * sl h + 𝔞 (ap2 (prodF A) N z) * sl budget

#print axioms total
#print axioms half

end LeanProofs.IPRA.Foundations.ProductLoss
