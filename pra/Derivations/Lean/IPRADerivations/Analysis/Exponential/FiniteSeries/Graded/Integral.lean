import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.Valuation
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedFraction

/-! The actual scalar term at the selected root component has
prime-integral denominator after normalization. The exponent of p
in its input uses the combined grade before extracting any factors. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.Analysis.GradedExponential

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.SequenceProducts
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalIntegerNormalization (normalize subst_normalize)
open ExponentialScales (scales)
open ExponentialScalar (divisor subst_divisor divisor_positive divisor_value)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export RationalPrimeDivisibility (graded_fraction_integral)

def gradedExponentialTerm (p W D A Z m : PTm n) :=
  normalize (ZT.ofNat (pw p (exponentialWhole p W D A m) * entryProduct Z m)) (divisor p m)
ipra_subst gradedExponentialTerm [subst_normalize,ZT.subst_ofNat,subst_divisor]

def expansionTerm (p W D l x : PTm n) :=
  RationalArithmetic.multiply (fstT x)
    (gradedExponentialTerm p W D (fstT l) (sndT x) (sndT l))
ipra_subst expansionTerm [RationalArithmetic.subst_multiply]

theorem graded_exponential_integral (p W D I C A Z m : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W)
    (scale : Γ ⊢[PRAAx] scales p D I C) (hI : Γ ⊢[PRAAx] le I D)
    (h : Γ ⊢[PRAAx] gradedList p W D I A Z m) :
    Γ ⊢[PRAAx] integral p (gradedExponentialTerm p W D A Z m) := by
  unfold gradedExponentialTerm
  ipra_rw [graded_numerator p W D I A Z m h] using [subst_integral,subst_normalize,ZT.subst_ofNat]
  exact graded_fraction_integral _ _ _ _ hp (divisor_positive p m hp)
    (le_congr (divisor_value p m hp).eqSymm (.eqRefl _)
      (graded_exponential_cover p W D I C A m hp hW scale hI))

#print axioms graded_exponential_integral

end LeanProofs.IPRA.Analysis.GradedExponential
