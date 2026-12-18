import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFactorialIntegral
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder
import IPRADerivations.Core.LinearCombination

/-! # Prime valuation of a rational raised to a signed exponent -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalPrimeValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.ValuationMul (val_zero_of_not_dvd)
open GaussianRationalSyntheticBounds (natCode)
open RationalDivision (divide subst_divide)
open RationalFactorialIntegral (value_natCode)
open RationalPrimeValuationOrder (value_divide)
open RationalScalarPowerGaussianEmbedding (power subst_power)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q Q : PTm n}

def signedPower (q : PTm n) (k : ZT n) := divide (power q k.pos) (power q k.neg)

ipra_subst signedPower [subst_divide,subst_power]

theorem value_signedPower (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] nonzero q) :
    Γ ⊢[PRAAx] nonzero (signedPower q k) ⋏
      ZT.eq (value p (signedPower q k)) (k*value p q) := by
  have a := value_power p q k.pos hp hq
  have b := value_power p q k.neg hp hq
  have v := value_divide _ _ _ hp a.andE₁ b.andE₁
  refine .andI v.andE₁ (ZT.derive ?_)
  unfold signedPower
  rw [ZT.toZ_eq v.andE₂,ZT.toZ_sub,ZT.toZ_eq a.andE₂,ZT.toZ_eq b.andE₂]
  simp only [ZT.toZ_mul,ZT.toZ_ofNat]
  unfold ZT.toZ
  ring

theorem value_signedPower_unit (k : ZT n) (hp : Γ ⊢[PRAAx] prime p)
    (hQ : Γ ⊢[PRAAx] le one Q) (nd : Γ ⊢[PRAAx] neg (dvd p Q)) :
    Γ ⊢[PRAAx] nonzero (signedPower (natCode Q) k) ⋏
      ZT.eq (value p (signedPower (natCode Q) k)) (ZT.ofNat zero) := by
  have h := value_natCode p Q hp hQ
  have e := val_zero_of_not_dvd hp.andE₁ (Common.pos_of_one_le hQ) nd
  have v := value_signedPower k hp h.andE₁
  refine .andI v.andE₁ (ZT.derive ?_)
  rw [ZT.toZ_eq v.andE₂,ZT.toZ_mul,ZT.toZ_eq h.andE₂]
  simp only [ZT.toZ_ofNat,natEq e]
  ipra_simps
  ring

#print axioms value_signedPower
#print axioms value_signedPower_unit

end LeanProofs.IPRA.Analysis.RationalPrimeValuation
