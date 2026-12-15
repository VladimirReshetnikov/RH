import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedFraction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordIntegralFraction

/-! A vanishing product needs no grade estimate. Otherwise every entry in every occupied block is nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.SequenceProducts
open LeanProofs.IPRA.Foundations.PowerBlocks
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply integral_normalize)
open TerminalJetExponential (scales divisor subst_divisor divisor_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalPrimeDivisibility (zero_normalized)

theorem paid_fraction_zero (p u J X m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] entryProduct (blockMap blockProduct p J X m) m ≐ zero) :
    Γ ⊢[PRAAx] integral p (paidFraction p u J X m) := by
  unfold paidFraction
  ipra_rw [h,mul_zero] using [subst_integral,subst_normalize,ZT.subst_ofNat]
  exact zero_normalized _ _ hp (divisor_positive p m hp)

#print axioms paid_fraction_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
