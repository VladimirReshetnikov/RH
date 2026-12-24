import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.QuadraticProduct

/-! # The product of p²/((p−1)(p+1)) for 2 ≤ p ≤ N+1

The factors p/(p−1) and p/(p+1) telescope in opposite directions.
Clearing denominators gives the exact formula 2(N+1)/(N+2), including N = 0. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.ReciprocalSquareProduct

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev top : PTm 2 := QuadraticProduct.denominator
def bottom : PTm 2 := succ (var 0) * succ (succ (succ (var 0)))

theorem top_at (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 top i x ≐ succ (succ i) * succ (succ i) :=
  QuadraticProduct.denominator_at i x

theorem bottom_at (i x : PTm n) :
    Γ ⊢[PRAAx] inst2 bottom i x ≐ succ i * succ (succ (succ i)) := by
  simp only [inst2,bottom,PTm.subst_mul,PTm.subst_succ,Syn.subst_var]
  exact .eqRefl _

theorem ordered (i x : PTm n) :
    Γ ⊢[PRAAx] le (inst2 bottom i x) (inst2 top i x) := by
  ipra_rw [bottom_at,top_at]
  ipra_le 1

private theorem step {i A B : PTm n}
    (h : Γ ⊢[PRAAx] succ (succ i) * A ≐ two * succ i * B) :
    let q := succ (succ i)
    Γ ⊢[PRAAx] succ q * (A * (q*q)) ≐ two * q * (B * (succ i * succ q)) := by
  intro q
  ipra_lc [q] 𝔞 q * 𝔞 (succ q) * natEq h

theorem telescope (N x : PTm n) :
    Γ ⊢[PRAAx] succ (succ N) * ap2 (prodF top) N x ≐
      two * succ N * ap2 (prodF bottom) N x := by
  ipra_induct N
  · ipra_rw* [prod_zero]
    ipra_lc [two]
  · ipra_step [ih]
    ipra_rw* [prod_succ',top_at,bottom_at]
    exact step ih

theorem bound (N x : PTm n) :
    Γ ⊢[PRAAx] le (ap2 (prodF top) N x) (two * ap2 (prodF bottom) N x) := by
  apply Common.mul_cancel_le (Common.one_le_succ (succ N))
  ipra_rw [telescope]
  ipra_le 2 * 𝔞 (ap2 (prodF bottom) N x)

theorem positive (N x : PTm n) : Γ ⊢[PRAAx] le one (ap2 (prodF bottom) N x) := by
  apply prod_one_le_bounded
  ipra_enter [_hi]
  ipra_rw [bottom_at]
  exact Common.one_le_mul _ _ (Common.one_le_succ _) (Common.one_le_succ _)

#print axioms top_at
#print axioms bottom_at
#print axioms ordered
#print axioms telescope
#print axioms bound
#print axioms positive

end LeanProofs.IPRA.Analysis.ReciprocalSquareProduct
