import IPRADerivations.AnalyticNumberTheory.Primes.Elementary.FactorialExcess

/-! # A bound for a truncated quotient near its cutoff

If the subtracted weight W covers Y at scale N, then the positive
part of the quotient with denominator q loses a factor of at least
p/N for every p ≤ q ≤ N. The clearing scale F is arbitrary. -/

set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 16100

namespace LeanProofs.IPRA.AnalyticNumberTheory.FactorialExcess

open_ipra


variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem cutoff_excess (p q Y W F N : PTm n)
    (hq : Γ ⊢[PRAAx] le one q) (lower : Γ ⊢[PRAAx] le p q)
    (cover : Γ ⊢[PRAAx] le Y (N*W)) :
    Γ ⊢[PRAAx] le (N*monus (quo F q*Y) (F*W)) (monus N p*Y*quo F q) := by
  have cap := le_trans (mul_le_mul_right (quo F q) lower)
    (Division.mul_quo_le (x := F) (Common.pos_of_one_le hq))
  refine le_congr (Common.monus_scale _ _ N) (.eqRefl _) ?_
  apply Order.monus_le_of_le_add
  ipra_le 𝔞 (Y*quo F q)*sl (Common.le_add_monus N p) + 𝔞 Y*sl cap + 𝔞 F*sl cover

theorem cutoff_power (p e Y W F N : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (he : Γ ⊢[PRAAx] le one e)
    (cover : Γ ⊢[PRAAx] le Y (N*W)) :
    Γ ⊢[PRAAx] le (N*positivePart p e Y W F) (monus N p*Y*quo F (pw p e)) :=
  cutoff_excess _ _ _ _ _ _ (pw_one_le hp e) (le_base_pw he) cover

#print axioms cutoff_excess
#print axioms cutoff_power

end LeanProofs.IPRA.AnalyticNumberTheory.FactorialExcess
