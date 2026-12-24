import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order

/-! # Multiplication by a unit on scaled residues

On the multiples of d modulo dq the order of p modulo q is a period
of multiplication by p. The formula includes the singleton case q = 1. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ResiduePeriod

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (mu ord order_cong)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_mul_left coprime_pow_left)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q u e : PTm n}

theorem iterate_coprime (s : PTm n) (hpq : Γ ⊢[PRAAx] gcd p q ≐ one)
    (huq : Γ ⊢[PRAAx] gcd u q ≐ one) :
    Γ ⊢[PRAAx] gcd (pw p s * u) q ≐ one :=
  coprime_mul_left (coprime_pow_left hpq s) huq

theorem scaled_return (d u : PTm n) (hpq : Γ ⊢[PRAAx] gcd p q ≐ one)
    (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] rem (d * (pw p (ord p q) * u)) (d*q) ≐ rem (d*u) (d*q) := by
  have h := Division.rem_mul_congr_all (order_cong hpq (Common.pos_of_one_le hq))
    (.eqRefl (rem u q))
  exact (Division.rem_scale d _ q).eqTrans
    ((congrMul (.eqRefl d) (h.eqTrans (rem_of_eq (one_mul u)))).eqTrans
      (Division.rem_scale d u q).eqSymm)

/-- A positive power of p accumulates a factor of at least two over a period. -/
theorem period_growth (q : PTm n) (hp : Γ ⊢[PRAAx] le two p) (he : Γ ⊢[PRAAx] le one e) :
    Γ ⊢[PRAAx] le two (pw (pw p e) (ord p q)) :=
  le_trans (le_trans hp (le_base_pw he)) (le_base_pw (Common.one_le_succ (mu p q)))

#print axioms iterate_coprime
#print axioms scaled_return
#print axioms period_growth

end LeanProofs.IPRA.AnalyticNumberTheory.ResiduePeriod
