import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.Order
import IPRADerivations.DiophantineNumberTheory.ModularCertificate
import IPRADerivations.Core.CertificateTactics

/-! The negative of a power acts by negation modulo H. When the base is
a unit, Euler's theorem supplies a reduced inverse for every exponent.
All congruences include the modulus one. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Order (phi_pos)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)
open LeanProofs.IPRA.Combinatorics.BinomialTheorem (congrPw)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq')
open LeanProofs.IPRA.DiophantineNumberTheory.ModularCertificate (rem_add_congr)
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_eq_of_eq rem_mul_congr_both rem_pow_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def negativePower (p H e : PTm n) := rem (monus H one * pw p e) H
ipra_subst negativePower [rem,pw]

def negativeInverse (p H e : PTm n) := negativePower p H (e * pred (phi H))
ipra_subst negativeInverse [subst_negativePower,phi,subst_ap2]

theorem negative_action (p H e x : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] rem (x * pw p e + rem (negativePower p H e * x) H) H ≐ zero := by
  have pos := Common.pos_of_one_le hH
  have eq : Γ ⊢[PRAAx] x * pw p e + monus H one * pw p e * x ≐ H * (x * pw p e) := by
    ipra_lc -𝔞 x * 𝔞 (pw p e) * natEq (eq_add_of_le hH)
  refine Prf.eqTrans ?_ (dvd_of_eq' pos eq)
  exact rem_add_congr pos (.eqRefl _) ((Division.rem_idempotent pos).eqTrans
    (rem_mul_congr_both pos (Division.rem_idempotent pos) (.eqRefl _)))

theorem negative_product (p H e : PTm n) (hH : Γ ⊢[PRAAx] le one H)
    (cop : Γ ⊢[PRAAx] gcd p H ≐ one) :
    Γ ⊢[PRAAx] rem (negativePower p H e * negativeInverse p H e) H ≐ rem one H := by
  have pos := Common.pos_of_one_le hH
  let u := monus H one
  let k := e * pred (phi H)
  have sign : Γ ⊢[PRAAx] rem (u*u) H ≐ rem one H := by
    refine rem_eq_of_eq pos (k₁ := one) (k₂ := u) ?_
    ipra_lc (1 - 𝔞 u) * natEq (eq_add_of_le hH)
  have exp : Γ ⊢[PRAAx] e+k ≐ phi H * e := by
    unfold k
    ipra_lc -𝔞 e * natEq (phi_pos pos)
  have prod : Γ ⊢[PRAAx] pw p e * pw p k ≐ pw (pw p (phi H)) e :=
    (pw_add _ _ _).eqSymm.eqTrans ((congrPw (.eqRefl _) exp).eqTrans (pw_pow _ _ _).eqSymm)
  have unit := (rem_pow_congr pos (Euler.euler_at cop pos) e).eqTrans
    (congrAp2 remF (pw_base_one e) (.eqRefl _))
  have pair : Γ ⊢[PRAAx] u * pw p e * (u * pw p k) ≐ u*u * (pw p e * pw p k) := by ipra_ring
  refine (rem_mul_congr_both pos (Division.rem_idempotent pos) (Division.rem_idempotent pos)).eqTrans ?_
  refine (congrAp2 remF pair (.eqRefl _)).eqTrans ?_
  exact (rem_mul_congr_both pos sign ((congrAp2 remF prod (.eqRefl _)).eqTrans unit)).eqTrans
    (congrAp2 remF (one_mul _) (.eqRefl _))

#print axioms subst_negativePower
#print axioms subst_negativeInverse
#print axioms negative_action
#print axioms negative_product

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic
