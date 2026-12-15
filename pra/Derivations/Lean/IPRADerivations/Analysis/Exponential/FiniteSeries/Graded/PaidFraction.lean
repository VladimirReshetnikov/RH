import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.BlockFractions

/-! One paid product of coupling powers is integral at the base prime. The denominator depends only on the number of exponential factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.PowerBlocks
open Primes (prime)
open LeanProofs.IPRA.Foundations.SequenceProducts
open RationalArithmetic (multiply)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply integral_normalize)
open ExponentialScales (scales)
open ExponentialScalar (divisor subst_divisor divisor_positive)
open RationalNaturalFractions (scale_fraction)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def paidFraction (p u J X m : PTm n) :=
  normalize (ZT.ofNat (pw p u * entryProduct (blockMap blockProduct p J X m) m)) (divisor p m)
ipra_subst paidFraction [subst_normalize,ZT.subst_ofNat,subst_divisor]

theorem paid_fraction_split (p W D u J A X m t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W) (hD : Γ ⊢[PRAAx] le one D)
    (amount : Γ ⊢[PRAAx] u ≐ powerWhole p W D J A m t) :
    Γ ⊢[PRAAx] paidFraction p u J X m ≐ multiply
      (normalize (ZT.ofNat (powerTail p W D J A X m t)) one)
      (gradedExponentialTerm p W D (blockMap blockLast p J A m) (blockMap blockLast p J X m) m) := by
  unfold paidFraction
  ipra_rw [amount,power_numerator p W D J A X m t hp hW hD] using [subst_normalize,ZT.subst_ofNat]
  exact scale_fraction _ _ _ (divisor_positive p m hp)

theorem paid_fraction_integral (p W D I C u J A X m t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W)
    (hI : Γ ⊢[PRAAx] le I D) (hs : Γ ⊢[PRAAx] scales p D I C)
    (amount : Γ ⊢[PRAAx] u ≐ powerWhole p W D J A m t)
    (rows : Γ ⊢[PRAAx] gradedList p W D I (blockMap blockLast p J A m) (blockMap blockLast p J X m) m) :
    Γ ⊢[PRAAx] integral p (paidFraction p u J X m) := by
  ipra_rw [paid_fraction_split p W D u J A X m t hp hW hs.andE₁ amount] using [subst_integral]
  exact integral_multiply _ _ _ hp
    (integral_normalize _ _ _ hp (le_refl _) (ValuationMul.not_dvd_one hp.andE₁))
    (graded_exponential_integral _ _ _ _ _ _ _ _ hp hW hs hI rows)

theorem paid_fraction_weighted (p W D I C u J A X m t w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W)
    (hI : Γ ⊢[PRAAx] le I D) (hs : Γ ⊢[PRAAx] scales p D I C)
    (amount : Γ ⊢[PRAAx] u ≐ powerWhole p W D J A m t)
    (rows : Γ ⊢[PRAAx] gradedList p W D I (blockMap blockLast p J A m) (blockMap blockLast p J X m) m)
    (hw : Γ ⊢[PRAAx] integral p w) :
    Γ ⊢[PRAAx] integral p (multiply w (paidFraction p u J X m)) :=
  integral_multiply _ _ _ hp hw (paid_fraction_integral _ _ _ _ _ _ _ _ _ _ _ hp hW hI hs amount rows)

#print axioms paid_fraction_split
#print axioms paid_fraction_integral
#print axioms paid_fraction_weighted

end LeanProofs.IPRA.Analysis.GradedExponential
