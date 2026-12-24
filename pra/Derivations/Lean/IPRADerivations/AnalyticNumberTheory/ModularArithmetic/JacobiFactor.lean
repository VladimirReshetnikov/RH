import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.JacobiKernel
import IPRADerivations.Core.PredecessorBounds

/-! # Factoring the Jacobi kernel by a change of variable

For 2 ≤ s < q the slope w satisfies (s−1)w ≡ s modulo q.
Substituting r ≡ wa changes r+s−rs into s(1−a). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi

open_ipra
open LeanProofs.IPRA.Foundations.ChineseRemainder (rem_pow_congr rem_mul_right_congr)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q s : PTm n}

private theorem pred_unit (hq : Γ ⊢[PRAAx] prime q) (hs : Γ ⊢[PRAAx] le two s)
    (lt : Γ ⊢[PRAAx] lt s q) : Γ ⊢[PRAAx] gcd (pred s) q ≐ one :=
  Gcd.coprime_symm (gcd_prime hq (Common.not_dvd_of_lt (Common.one_le_pred hs)
    (lt_of_le_of_lt (Common.predecessor_le s) lt)))

private theorem slope_cancel (hq : Γ ⊢[PRAAx] prime q) (hs : Γ ⊢[PRAAx] le two s)
    (lt : Γ ⊢[PRAAx] lt s q) :
    Γ ⊢[PRAAx] rem (pred s * slope q s) q ≐ rem s q := by
  have pos := prime_eq_succ_pred hq
  have inv := inverse_residue_mul (pred s) q pos (pred_unit hq hs lt)
  refine (rem_of_eq ?_).eqTrans ((rem_mul_right_congr s pos inv).eqTrans (rem_of_eq (one_mul s)))
  unfold slope
  ipra_ring

theorem slope_unit (hq : Γ ⊢[PRAAx] prime q) (hs : Γ ⊢[PRAAx] le two s)
    (lt : Γ ⊢[PRAAx] lt s q) : Γ ⊢[PRAAx] gcd (slope q s) q ≐ one := by
  have us := Gcd.coprime_symm (gcd_prime hq
    (Common.not_dvd_of_lt (Common.one_le_of_pos (Common.pos_of_two_le hs)) lt))
  refine (Gcd.gcd_mul_of_coprime (slope q s) (pred_unit hq hs lt)).eqSymm.eqTrans ?_
  exact (Gcd.gcd_rem _ _).eqSymm.eqTrans
    ((Gcd.congrGcd (slope_cancel hq hs lt) (.eqRefl q)).eqTrans ((Gcd.gcd_rem s q).eqTrans us))

private theorem linear_factor {a r : PTm n} (hq : Γ ⊢[PRAAx] prime q)
    (hs : Γ ⊢[PRAAx] le two s) (hr : Γ ⊢[PRAAx] rem (pred s * r) q ≐ rem (s*a) q) :
    Γ ⊢[PRAAx] rem (r + s + pred q * r * s) q ≐ rem (s * succ (pred q * a)) q := by
  have split : Γ ⊢[PRAAx] r + s + pred q * r * s ≐ s + pred q * (pred s * r) + q * r := by
    ipra_lc 𝔞 (pred q * r) * natEq (Common.pos_of_two_le hs) - 𝔞 r * natEq (prime_eq_succ_pred hq)
  refine (rem_of_eq split).eqTrans ((Division.rem_add_mul _ _ _).eqTrans ?_)
  refine (Division.rem_add_congr_all (.eqRefl _) (Division.rem_mul_congr_all (.eqRefl _) hr)).eqTrans ?_
  exact rem_of_eq (by ipra_ring)

theorem factor (j a : PTm n) (hq : Γ ⊢[PRAAx] prime q) (hs : Γ ⊢[PRAAx] le two s)
    (lt : Γ ⊢[PRAAx] lt s q) :
    Γ ⊢[PRAAx] rem (kernel q j (rem (slope q s * a) q) s) q ≐
      rem (argument q j a * companion q j s) q := by
  have pos := prime_eq_succ_pred hq
  have red := Division.rem_idempotent (x := slope q s * a) pos
  have hr : Γ ⊢[PRAAx] rem (pred s * rem (slope q s * a) q) q ≐ rem (s*a) q := by
    refine (Division.rem_mul_congr_all (.eqRefl _) red).eqTrans ?_
    refine (rem_of_eq ?_).eqTrans (rem_mul_right_congr a pos (slope_cancel hq hs lt))
    ipra_ring
  have power := (rem_pow_congr pos red j).eqTrans (rem_of_eq (pw_mul_bases _ _ _))
  unfold kernel argument companion
  refine (Division.rem_mul_congr_all power (linear_factor hq hs hr)).eqTrans ?_
  exact rem_of_eq (by ipra_ring)

#print axioms slope_unit
#print axioms factor

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.Jacobi
