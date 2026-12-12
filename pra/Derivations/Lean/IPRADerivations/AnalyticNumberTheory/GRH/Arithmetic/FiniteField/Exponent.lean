import IPRADerivations.AnalyticNumberTheory.GRH.Arithmetic.FiniteField.Parts
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Mangoldt.WeightedMangoldt

/-! Every order divides the maximum. For each prime, the
corresponding power in any order fits inside the prime
power in the maximum, so the valuation criterion applies. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField

open_ipra exports

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable {p d H a : PTm n}

theorem valuation_bound (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a)
    {q : PTm n} (hq : Γ ⊢[PRAAx] Primes.prime q) :
    Γ ⊢[PRAAx] le (Valuation.val q (order p d H a))
      (Valuation.val q (order p d H (maximal p d H))) := by
  have b := part_bound h ha hq
  ipra_cases (lt_or_le (Valuation.val q (order p d H (maximal p d H)))
    (Valuation.val q (order p d H a))) as [bad,ok] with [hq,b]
  · exact le_lt_absurd _ b (WeightedMangoldt.pw_lt_exp hq.andE₁ bad)
  · exact ok

theorem order_divides_maximal (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) :
    Γ ⊢[PRAAx] dvd (order p d H a) (order p d H (maximal p d H)) := by
  refine BinomialLcm.dvd_of_all_val_le (Common.pos_of_one_le (order_pos _ _ _ _))
    (Common.pos_of_one_le (order_pos _ _ _ _)) ?_
  ipra_enter [hp] with [h,ha] using [subst_valid,subst_member,subst_maximal,subst_order]
  exact valuation_bound h ha (Valuation.prime_of_isP hp)

def exponent (p d H : PTm n) := order p d H (maximal p d H)
ipra_subst exponent

theorem common_return (h : Γ ⊢[PRAAx] valid p d H) (ha : Γ ⊢[PRAAx] member p d a) :
    Γ ⊢[PRAAx] power p d H a (exponent p d H) ≐ one :=
  returns_of_dvd h ha (order_divides_maximal h ha)

theorem exponent_le (h : Γ ⊢[PRAAx] valid p d H) :
    Γ ⊢[PRAAx] le (exponent p d H) (size p d) :=
  minimal _ _ _ _ _ (size_pos h) (fermat h (maximal_mem h))

#print axioms order_divides_maximal
#print axioms common_return
#print axioms exponent_le

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WordField
