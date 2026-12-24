import IPRADerivations.Core.Header
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.OrderTactics

/-! # A telescoping bound for the product of 1 + 1/q²

The product over 2 ≤ q ≤ N+1 is at most 2(N+1)/(N+2).
In the induction step the surplus comes from
q⁴ − (q−1)(q+1)(q²+1) = 1. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.QuadraticProduct

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def denominator : PTm 2 := succ (succ (var 0)) * succ (succ (var 0))
def numerator : PTm 2 := succ denominator

theorem denominator_at (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 denominator i x ≐ succ (succ i) * succ (succ i) := by
  simp only [inst2,denominator,PTm.subst_mul,PTm.subst_succ,Syn.subst_var]
  exact .eqRefl _

theorem numerator_at (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 numerator i x ≐ succ (succ (succ i) * succ (succ i)) := by
  unfold inst2 numerator
  rw [PTm.subst_succ]
  exact congrSucc (denominator_at i x)

theorem ordered (i x : PTm n) :
    Γ ⊢[PRAAx] le (inst2 denominator i x) (inst2 numerator i x) :=
  le_congr (denominator_at i x).eqSymm (numerator_at i x).eqSymm (le_succ_self _)

private theorem step {i A B : PTm n}
    (h : Γ ⊢[PRAAx] le (succ (succ i) * A) (two * succ i * B)) :
    let q := succ (succ i)
    Γ ⊢[PRAAx] le (succ q * (A * succ (q*q))) (two * q * (B * (q*q))) := by
  intro q
  apply Common.mul_cancel_le (Common.one_le_succ (succ i))
  ipra_le [q] 𝔞 (succ q) * 𝔞 (succ (q*q)) * sl h + 2 * 𝔞 B

theorem prefix_bound (N x : PTm n) :
    Γ ⊢[PRAAx] le (succ (succ N) * ap2 (prodF numerator) N x)
      (two * succ N * ap2 (prodF denominator) N x) := by
  ipra_induct N
  · ipra_rw* [prod_zero]
    ipra_le!
  · ipra_step [ih]
    ipra_rw* [prod_succ',numerator_at,denominator_at]
    exact step ih

theorem bound (N x : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (prodF numerator) N x) (two * ap2 (prodF denominator) N x) := by
  apply Common.mul_cancel_le (Common.one_le_succ (succ N))
  ipra_le sl (prefix_bound (Γ := Γ) N x) + 2 * 𝔞 (ap2 (prodF denominator) N x)

#print axioms numerator_at
#print axioms denominator_at
#print axioms ordered
#print axioms prefix_bound
#print axioms bound

end LeanProofs.IPRA.Analysis.QuadraticProduct
