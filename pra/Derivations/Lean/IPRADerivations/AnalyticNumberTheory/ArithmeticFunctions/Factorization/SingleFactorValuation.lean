import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation
import IPRADerivations.Core.InductTactics

/-! # Reading a valuation from a divisibility test

If q² does not divide x, the valuation equals the indicator that
q divides x. A product congruent to q modulo any higher power
gives this bound for either factor. Primality is unnecessary. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Valuation

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {q x y k : PTm n}

theorem no_square_of_product (hq : Γ ⊢[PRAAx] le two q) (hk : Γ ⊢[PRAAx] le two k)
    (product : Γ ⊢[PRAAx] rem (x*y) (pw q k) ≐ rem q (pw q k)) :
    Γ ⊢[PRAAx] neg (dvd (pw q two) x) := by
  have low := rem_congr_of_dvd (Common.pw_dvd_of_le q hk) product
  have small : Γ ⊢[PRAAx] lt q (pw q two) :=
    lt_congr (pw_one q) (.eqRefl _) (pw_lt_pw_exp hq (le_refl two))
  exact .impI ((Common.not_dvd_of_lt (le_trans Common.one_le_two hq) small).wk.impE
    (low.wk.eqSymm.eqTrans (dvd_mul_all y .hyp0)))

theorem single_factor (hq : Γ ⊢[PRAAx] le two q)
    (small : Γ ⊢[PRAAx] neg (dvd (pw q two) x)) :
    Γ ⊢[PRAAx] (x ≐ succ (pred x)) ⋏ (val q x ≐ eqb (rem x q) zero) := by
  ipra_cases (eq_or_ne (rem x q) zero) as [hit,miss] with [hq,small]
  · have v := exact_of_dvd_not_dvd hq (dvd_congr_left (pw_one q).eqSymm hit) small
    exact .andI v.andE₁ (v.andE₂.eqTrans (eqb_of_eq hit).eqSymm)
  · have v := exact_of_dvd_not_dvd (e := zero) (m := x) hq
      (dvd_congr_left (pw_zero q).eqSymm (dvd_of_multiple (one_mul _).eqSymm))
      (.impI (miss.wk.impE (dvd_congr_left (pw_one q) .hyp0)))
    exact .andI v.andE₁ (v.andE₂.eqTrans (eqb_of_ne miss).eqSymm)

#print axioms no_square_of_product
#print axioms single_factor

end LeanProofs.IPRA.AnalyticNumberTheory.Valuation
