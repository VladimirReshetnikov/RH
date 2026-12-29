import IPRADerivations.Foundations.ChineseRemainder
import IPRADerivations.Foundations.NumeralParity
import IPRADerivations.Core.LogicTactics

/-! # Halving a truncated difference of even numbers

Adding one to any power of an odd number gives a multiple of two.
Subtracting another multiple of two preserves evenness, including
when the subtraction truncates to zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.EvenDifference

open_ipra
open ChineseRemainder (rem_eq_of_eq' rem_pow_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {a m w ρ k : PTm n}

theorem even_monus {u v : PTm n} (hu : Γ ⊢[PRAAx] u ≐ two * v)
    (hm : Γ ⊢[PRAAx] m ≐ two * w) :
    Γ ⊢[PRAAx] monus u m ≐ two * quo (monus u m) two := by
  have h : Γ ⊢[PRAAx] rem (monus u m) two ≐ zero := by
    ipra_rcases le_total u m as small | large with [hu,hm]
    · exact (congrAp2 remF small (.eqRefl two)).eqTrans (rem_zero _)
    refine Prf.eqTrans ?_ (rem_zero two)
    refine rem_eq_of_eq' (k₁ := w) (k₂ := v) ?_
    exact (congrAdd (.eqRefl _) hm.eqSymm).eqTrans ((add_comm _ _).eqTrans
      ((eq_add_of_le large).eqSymm.eqTrans (hu.eqTrans (zero_add _).eqSymm)))
  exact (div_mod _ one).andE₁.eqTrans ((congrAdd (.eqRefl _) h).eqTrans (add_zero _))

theorem odd_sub (ha : Γ ⊢[PRAAx] rem a two ≐ one) (hm : Γ ⊢[PRAAx] m ≐ two * w) :
    Γ ⊢[PRAAx] monus (succ a) m ≐ two * quo (monus (succ a) m) two := by
  refine even_monus (v := succ (quo a two)) ?_ hm
  exact (congrSucc ((div_mod _ one).andE₁.eqTrans (congrAdd (.eqRefl _) ha))).eqTrans (by ipra_ring)

theorem odd_power_sub (e : PTm n) (ha : Γ ⊢[PRAAx] rem a two ≐ one)
    (hm : Γ ⊢[PRAAx] m ≐ two * w) :
    Γ ⊢[PRAAx] monus (succ (pw a e)) m ≐ two * quo (monus (succ (pw a e)) m) two := by
  have odd := (rem_pow_congr (Common.succ_pos one) (ha.eqTrans (rem_self_succ one).eqSymm) e).eqTrans
    ((congrAp2 remF (pw_base_one e) (.eqRefl two)).eqTrans (rem_self_succ one))
  exact odd_sub odd hm

theorem three_power_sub (e : PTm n) (hm : Γ ⊢[PRAAx] m ≐ two * ρ + two) :
    Γ ⊢[PRAAx] monus (succ (pw (num 3) e)) m ≐
      two * quo (monus (succ (pw (num 3) e)) m) two :=
  odd_power_sub e (NumeralPrimes.num_odd ⟨1,rfl⟩)
    (w := succ ρ) (hm.eqTrans (by ipra_ring))

theorem pow_half_square (d : PTm n) (h : Γ ⊢[PRAAx] k ≐ two * quo k two) :
    Γ ⊢[PRAAx] pw d (quo k two) * pw d (quo k two) ≐ pw d k :=
  (pw_add _ _ _).eqSymm.eqTrans (congrAp2 powF (h.eqTrans (by ipra_ring)).eqSymm (.eqRefl _))

#print axioms odd_sub
#print axioms odd_power_sub
#print axioms three_power_sub
#print axioms pow_half_square

end LeanProofs.IPRA.Foundations.EvenDifference
