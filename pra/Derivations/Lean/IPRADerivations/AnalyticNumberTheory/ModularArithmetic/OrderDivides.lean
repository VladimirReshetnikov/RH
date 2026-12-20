import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order

/-!
# The order of a residue divides exactly the exponents of the identity

Packet: `diophantine-number-theory/number_theory_ipra_2026-11-22`, `chapters/elementary.tex`, Theorem `el:order`
(and `chapters/quadratic.tex`, Lemma `qr:orders`, first assertion): for `gcd(a, N) = 1` and `d = ord(a, N)`,
`a^t ≡ 1 (mod N)` exactly when `d ∣ t`.

`Order.order_dvd_of_pow` proves the forward implication by division with remainder.
Its totient case is `Order.order_dvd_totient`. Here `pow_of_order_dvd` proves the converse.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.OrderDivides

open_ipra exports
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.AnalyticNumberTheory.Order (ord order_cong pw_rem_congr pw_one_base)

export LeanProofs.IPRA.AnalyticNumberTheory.Order (order_dvd_of_pow)

variable {n : ℕ} {Γ : List (Fm PTm n)}

section Spec

variable {a N : PTm n} (ha : Γ ⊢[PRAAx] gcd a N ≐ one) (hN : Γ ⊢[PRAAx] N ≐ succ (pred N))
include ha hN

/-- `ord(a, N) ∣ t` gives `a^t ≡ 1 (mod N)`. -/
theorem pow_of_order_dvd {t : PTm n} (hd : Γ ⊢[PRAAx] dvd (ord a N) t) :
    Γ ⊢[PRAAx] rem (pw a t) N ≐ rem one N := by
  have e := eq_of_dvd hd
  have e₁ : Γ ⊢[PRAAx] pw a t ≐ pw (pw a (ord a N)) (quo t (ord a N)) :=
    (congrPw (.eqRefl _) e).eqTrans (pw_mul _ _ _).eqSymm
  have e₂ := pw_rem_congr hN (order_cong ha hN) (quo t (ord a N))
  exact (congrAp2 remF e₁ (.eqRefl _)).eqTrans (e₂.eqTrans (congrAp2 remF (pw_one_base _) (.eqRefl _)))

end Spec

end LeanProofs.IPRA.AnalyticNumberTheory.OrderDivides
