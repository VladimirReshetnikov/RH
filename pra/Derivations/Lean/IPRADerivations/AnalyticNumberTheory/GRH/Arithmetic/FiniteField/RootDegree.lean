import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.UnitIndices
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order

/-! Field degrees for which the multiplicative group size is a multiple of m. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord order_cong phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_of_balanced_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Compute divisibility of the prospective group size before choosing a field polynomial. -/
theorem size_divisible {p F m : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (hm : Γ ⊢[PRAAx] le one m) (eq : Γ ⊢[PRAAx] rem (pw p F) m ≐ rem one m) :
    Γ ⊢[PRAAx] dvd m (size p F) := by
  have card : Γ ⊢[PRAAx] size p F + one ≐ pw p F :=
    (add_comm _ _).eqTrans (eq_add_of_le (le_trans (le_trans Common.one_le_two hp.andE₁)
      (le_base_pw hF))).eqSymm
  exact (rem_of_balanced_add (Common.pos_of_one_le hm) card (zero_add one) (.eqRefl _) eq).eqTrans
    (rem_zero m)

theorem order_degree {p m : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (cop : Γ ⊢[PRAAx] gcd p m ≐ one) :
    Γ ⊢[PRAAx] le one (ord p m) ⋏ dvd m (size p (ord p m)) :=
  .andI (Common.one_le_succ _) (size_divisible hp (Common.one_le_succ _) hm
    (order_cong cop (Common.pos_of_one_le hm)))

theorem totient_degree {p m : PTm n} (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (cop : Γ ⊢[PRAAx] gcd p m ≐ one) :
    Γ ⊢[PRAAx] le one (phi m) ⋏ dvd m (size p (phi m)) := by
  have pos := Common.pos_of_one_le hm
  have deg := Common.one_le_of_pos (phi_pos pos)
  exact .andI deg (size_divisible hp deg hm (Euler.euler_at cop pos))

#print axioms size_divisible
#print axioms order_degree
#print axioms totient_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
