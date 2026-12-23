import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.NetThreshold
import IPRADerivations.Core.Division

/-! # Paying a repeated surcharge with one power of the prime

At each of L steps the quotient of 2U by p pays for a surcharge of
at most 3U in the scaled price. The sum of the quotients fits inside
any exponent J with 2LU ≤ pJ. This permits rounding once for the chain. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p U L J : PTm n}

def collisionCredit (p U : PTm n) := quo (two*U) p
ipra_subst collisionCredit [quo,subst_ap2]

theorem collision_credit_lower (hp : Γ ⊢[PRAAx] le one p)
    (large : Γ ⊢[PRAAx] le (two*p) U) :
    Γ ⊢[PRAAx] le (num 3*U) (two*p*collisionCredit p U) := by
  have upper := Division.lt_mul_succ_quo (x := two*U) (Common.pos_of_one_le hp)
  ipra_le [collisionCredit] 2*sl (le_of_lt upper) + sl large

theorem collision_credit_total (hp : Γ ⊢[PRAAx] le one p)
    (cover : Γ ⊢[PRAAx] le (two*L*U) (p*J)) :
    Γ ⊢[PRAAx] le (L*collisionCredit p U) J := by
  have lo := Division.mul_quo_le (x := two*U) (Common.pos_of_one_le hp)
  apply Common.mul_cancel_le hp
  ipra_le [collisionCredit] 𝔞 L*sl lo + sl cover

/-- Compare the full surcharge with a price computed at rate zero. -/
theorem net_price_credit (L μ A B Z T c a live : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (large : Γ ⊢[PRAAx] le (two*p) U)
    (cap : Γ ⊢[PRAAx] le (a*live) U) :
    Γ ⊢[PRAAx] zle (netPrice p L μ A B Z T (L*a*live) c (ZT.ofNat (collisionCredit p U)))
      (netPrice p L μ A B Z T (zero*a*live) c (ZT.ofNat zero)) := by
  ipra_zle [netPrice] 𝔞 L*(3*sl cap + sl (collision_credit_lower hp large))

#print axioms collision_credit_lower
#print axioms collision_credit_total
#print axioms net_price_credit

end LeanProofs.IPRA.Analysis.GradedExponential
