import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicBasisTest
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalWeightedMultiplicationMatrix
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.IntegralTail
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeValuationOrder

/-! # A local lower bound on a monic norm

If every coefficient is divisible locally by the rational scalar c,
the norm is divisible by its degree-th power.
-/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.RationalMonicBasisTest

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDivision (reciprocal)
open RationalIntegralBuffers (coefficients)
open RationalMonicScalarNorm (norm)
open RationalPrimeValuation (nonzero value value_multiply value_power value_nonnegative_of_integral)
open RationalPrimeValuationOrder (value_reciprocal)
open RationalScalarRows (rows shaped)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p c F G m : PTm n}

theorem lower (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hc : Γ ⊢[PRAAx] nonzero c)
    (hn : Γ ⊢[PRAAx] nonzero (norm (rows F m) (rows G m) m))
    (f : Γ ⊢[PRAAx] coefficients p F m)
    (g : Γ ⊢[PRAAx] RationalWeightedLocal.coefficients p (reciprocal c) G m) :
    Γ ⊢[PRAAx] zle (ZT.ofNat m*value p c) (value p (norm (rows F m) (rows G m) m)) := by
  have h := RationalWeightedMultiplicationMatrix.integral_norm _ _ _ _ _ hp hm
    (shaped _ _) (shaped _ _) (field _ _ _ f) (RationalWeightedCompanion.field _ _ _ _ g)
  have inv := value_reciprocal _ _ hp hc
  have pow := value_power _ _ m hp inv.andE₁
  have prod := value_multiply _ _ _ hp pow.andE₁ hn
  ipra_zle zsl (value_nonnegative_of_integral hp h) with
    -(ZT.toZ_eq prod.andE₂ + ZT.toZ_eq pow.andE₂ + 𝔞 m*ZT.toZ_eq inv.andE₂)

#print axioms lower

end LeanProofs.IPRA.Analysis.RationalMonicBasisTest
