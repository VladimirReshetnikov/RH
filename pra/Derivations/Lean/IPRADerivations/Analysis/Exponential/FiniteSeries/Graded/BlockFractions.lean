import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.BlockProducts
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalFractions

/-! # Absorb the preceding factors into a prime-integral weight -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7900

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.PowerBlocks
open LeanProofs.IPRA.Foundations.SequenceProducts
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_associative multiply_congr)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalDeterminantPrimeIntegral (integral integral_multiply integral_normalize)
open ExponentialScalar (divisor subst_divisor divisor_positive)
open ValuationMul (not_dvd_one)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export RationalNaturalFractions (scale_fraction)

def powerFraction (p W D J A X m t : PTm n) :=
  normalize (ZT.ofNat (pw p (powerWhole p W D J A m t) *
    entryProduct (blockMap blockProduct p J X m) m)) (divisor p m)
ipra_subst powerFraction [subst_normalize,ZT.subst_ofNat,subst_divisor]

def powerWeight (p W D J A X m t w : PTm n) :=
  multiply w (normalize (ZT.ofNat (powerTail p W D J A X m t)) one)
ipra_subst powerWeight [subst_multiply,subst_normalize,ZT.subst_ofNat]

theorem power_weight_integral (p W D J A X m t w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hw : Γ ⊢[PRAAx] integral p w) :
    Γ ⊢[PRAAx] integral p (powerWeight p W D J A X m t w) :=
  integral_multiply _ _ _ hp hw (integral_normalize _ _ _ hp (le_refl _) (not_dvd_one hp.andE₁))

theorem power_fraction_split (p W D J A X m t w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] multiply w (powerFraction p W D J A X m t) ≐
      multiply (powerWeight p W D J A X m t w) (gradedExponentialTerm p W D
        (blockMap blockLast p J A m) (blockMap blockLast p J X m) m) := by
  refine Prf.eqTrans ?_ (multiply_associative _ _ _).eqSymm
  apply multiply_congr (.eqRefl _)
  unfold powerFraction
  ipra_rw [power_numerator p W D J A X m t hp hW hD] using [subst_normalize,ZT.subst_ofNat]
  exact scale_fraction _ _ _ (divisor_positive p m hp)

#print axioms power_weight_integral
#print axioms power_fraction_split

end LeanProofs.IPRA.Analysis.GradedExponential
