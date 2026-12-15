import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedFraction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordIntegralShift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordScaleBalance
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordProductBlocks

/-! Pay the denominator of a product at the output word's scale, allowing either sign of the prime power shift. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Foundations.SequenceProducts
open LeanProofs.IPRA.Foundations.PowerBlocks
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open TerminalFillingKronecker (totalDegree)
open Fermat (subst_prime)
open MinorSubst (degreeWord subst_degreeWord)
open ReplayLinear (gradesAt transposeInput tariffsAt)
open RationalArithmetic (multiply subst_multiply)
open GaussianRationalSyntheticBounds (natCode)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply integral_normalize)
open TerminalJetExponential (scales divisor_positive)
open RationalIntegerNormalization (subst_normalize)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open RationalPrimeDivisibility (zero_normalized)

theorem shifted_zero (p u v J Z m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] entryProduct (blockMap blockProduct p J Z m) m ≐ zero) :
    Γ ⊢[PRAAx] integral p (shiftedFraction p u v J Z m) := by
  unfold shiftedFraction
  ipra_rw [h,mul_zero] using [subst_integral,subst_normalize,ZT.subst_ofNat]
  exact zero_normalized _ _ hp (Common.one_le_mul _ _
    (pw_one_le (le_trans Common.one_le_two hp.andE₁) _) (divisor_positive _ _ hp))

theorem shifted_integral (p W D I C d g J A Z m r u v : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hW : Γ ⊢[PRAAx] le one W)
    (hI : Γ ⊢[PRAAx] le I D) (hs : Γ ⊢[PRAAx] scales p D I C)
    (fee : Γ ⊢[PRAAx] mass p J A m + r ≐ g)
    (budget : Γ ⊢[PRAAx] scaleRoom p W D d m u v)
    (rows : Γ ⊢[PRAAx] gradedList p W D I (blockMap blockLast p J A m) (blockMap blockLast p J Z m) m) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p (quo (W*d + g) (W*D))))
      (shiftedFraction p u v J Z m)) := by
  have amount := power_balance p W D J A m d g r u v hW hs.andE₁ fee budget
  ipra_rw [shift_fraction p _ u v J Z m _ hp amount] using [subst_integral]
  exact paid_fraction_integral _ _ _ _ _ _ _ _ _ _ _ hp hW hI hs (.eqRefl _) rows

#print axioms shifted_zero
#print axioms shifted_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
