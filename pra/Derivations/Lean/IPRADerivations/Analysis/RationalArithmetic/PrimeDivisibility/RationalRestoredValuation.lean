import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedNormProducts
import IPRADerivations.Core.OrderTactics

/-! # Recover a local valuation after removing a common scale

A single identity X C^e = Y controls every prime. Nonnegative
valuations of extra rational factors can only improve the bound. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalArithmetic (multiply)
open RationalDivision (rationalEq_of_eq)
open RationalScalarPowerGaussianEmbedding (power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y C K g p e : PTm n}

theorem restored_nonzero (h : Γ ⊢[PRAAx] multiply X (power C e) ≐ Y)
    (hy : Γ ⊢[PRAAx] nonzero Y) : Γ ⊢[PRAAx] nonzero X :=
  nonzero_left (nonzero_congr h.eqSymm hy)

theorem restored_value (P : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] multiply X (power C e) ≐ Y)
    (hy : Γ ⊢[PRAAx] nonzero Y) (hc : Γ ⊢[PRAAx] nonzero C) (hk : Γ ⊢[PRAAx] nonzero K) :
    Γ ⊢[PRAAx] ZT.eq (value p (power X P) + ZT.ofNat (e*P)*value p (multiply K C))
      (value p (power Y P) + ZT.ofNat (e*P)*value p K) := by
  have hx := restored_nonzero h hy
  have eq := congr_value _ _ _ hp hy (rationalEq_of_eq h)
  have pow := value_power _ _ e hp hc
  have mul := value_multiply _ _ _ hp hx pow.andE₁
  have corr := value_multiply _ _ _ hp hk hc
  ipra_lc ZT.toZ_eq (value_power _ _ P hp hx).andE₂ - ZT.toZ_eq (value_power _ _ P hp hy).andE₂ +
    𝔞 (e*P)*ZT.toZ_eq corr.andE₂ +
    𝔞 P*(ZT.toZ_eq eq.andE₂ - ZT.toZ_eq mul.andE₂ - ZT.toZ_eq pow.andE₂)

theorem restored_lower (P u : PTm n) (t : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] multiply X (power C e) ≐ Y)
    (hy : Γ ⊢[PRAAx] nonzero Y) (hc : Γ ⊢[PRAAx] nonzero C) (hk : Γ ⊢[PRAAx] nonzero K)
    (hg : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p g))
    (hk' : Γ ⊢[PRAAx] zle (ZT.ofNat zero) (value p K))
    (low : Γ ⊢[PRAAx] zle t (value p (power Y P))) :
    Γ ⊢[PRAAx] zle t (value p (power X P) +
      ZT.ofNat (e*P)*(ZT.ofNat u*value p g + value p (multiply K C))) := by
  have exactValue := restored_value P hp h hy hc hk
  ipra_zle zsl low + 𝔞 (e*P*u)*zsl hg + 𝔞 (e*P)*zsl hk' with ZT.toZ_eq exactValue

#print axioms restored_nonzero
#print axioms restored_value
#print axioms restored_lower

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
