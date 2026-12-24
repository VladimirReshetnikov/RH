import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.AuxiliaryGeometricFactor
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.PrimePowerOrder
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Radical
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.FactorVector

/-! # An auxiliary prime congruent to one modulo a prime power

For a positive exclusion product D take g = pD and x = g^(p^(a−1)).
Every prime factor of 1+x+⋯+x^(p−1) misses g and gives g exact
order p^a. The least prime factor makes the choice explicit. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.Algebra.PowerDifference (gd)
open Primes (prime lpf)
open FactorVector (lpf_prime' lpf_dvd' subst_lpf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p a D g r : PTm n}

theorem geometric_prime_order (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] le one a)
    (hr : Γ ⊢[PRAAx] prime r) (hg : Γ ⊢[PRAAx] dvd p g)
    (dr : Γ ⊢[PRAAx] dvd r (gd (pw g (pw p (pred a))) one p)) :
    Γ ⊢[PRAAx] neg (dvd r g) ⋏ (Order.ord g r ≐ pw p a) := by
  have pos := le_trans Common.one_le_two hp.andE₁
  have off := geometric_factor_avoids pos hr.andE₁ dr
  have div := Common.dvd_pw g (pw_one_le pos (pred a))
  have miss : Γ ⊢[PRAAx] neg (dvd r g) :=
    .impI (off.wk.impE (dvd_trans_all .hyp0 div.wk))
  have missP : Γ ⊢[PRAAx] neg (dvd r p) :=
    .impI (miss.wk.impE (dvd_trans_all .hyp0 hg.wk))
  have previous := geometric_factor_nontrivial pos hr.andE₁ dr missP
  have cop := Gcd.coprime_symm (gcd_prime hr miss)
  refine .andI miss (PrimePowerOrder.exact_order p g r a hp (prime_eq_succ_pred hr) cop ?_
    (.impI previous.wk))
  have split := (congrAp2 powF (Common.pos_of_one_le ha) (.eqRefl p)).eqTrans (pw_succ _ _)
  exact (rem_of_eq ((congrAp2 powF split (.eqRefl g)).eqTrans (pw_pow _ _ _).eqSymm)).eqTrans
    (geometric_factor_period dr)

def auxiliaryPrime (p a D : PTm n) := lpf (gd (pw (p*D) (pw p (pred a))) one p)
ipra_subst auxiliaryPrime [subst_lpf,gd,pw,subst_ap2,subst_pairT]

theorem auxiliary_prime (hp : Γ ⊢[PRAAx] prime p) (ha : Γ ⊢[PRAAx] le one a)
    (hd : Γ ⊢[PRAAx] le one D) :
    let r := auxiliaryPrime p a D
    Γ ⊢[PRAAx] prime r ⋏ neg (dvd r D) ⋏ (rem r (pw p a) ≐ one) := by
  intro r
  have pos := Common.one_le_mul _ _ (le_trans Common.one_le_two hp.andE₁) hd
  have large := geometric_factor_large (pw_one_le pos (pw p (pred a))) hp.andE₁
  have hr : Γ ⊢[PRAAx] prime r := lpf_prime' large
  have spec := geometric_prime_order hp ha hr (dvd_mul_all D (dvd_refl p)) (lpf_dvd' large)
  have cop := Gcd.coprime_symm (gcd_prime hr spec.andE₁)
  have period := Order.order_dvd_totient cop (prime_eq_succ_pred hr)
  have div := dvd_congr (Radical.phi_prime hr) (dvd_congr_left spec.andE₂ period)
  have size := le_trans hp.andE₁ (le_base_pw ha)
  refine .andI hr (.andI (.impI (spec.andE₁.wk.impE ?_)) ?_)
  · exact dvd_congr (mul_comm _ _) (dvd_mul_all p .hyp0)
  · exact (rem_of_eq (eq_add_of_le (le_trans Common.one_le_two hr.andE₁))).eqTrans
      ((rem_add_of_dvd one div).eqTrans (Euler.rem_small size size))

#print axioms geometric_prime_order
#print axioms subst_auxiliaryPrime
#print axioms auxiliary_prime

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
