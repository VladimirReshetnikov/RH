import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ClearedFraction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordIntegralFraction

/-! A vanishing product needs no grade estimate. Otherwise every entry in every occupied block is nonzero. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalIntegerNormalization (normalize subst_normalize)
open RationalDeterminantPrimeIntegral (integral subst_integral integral_multiply integral_normalize)
open TerminalJetExponential (scales divisor subst_divisor divisor_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open RationalPrimeDivisibility (zero_normalized)

theorem paid_fraction_zero (p u J X m : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] gradeInput (blockMap blockProduct p J X m) m ≐ zero) :
    Γ ⊢[PRAAx] integral p (paidFraction p u J X m) := by
  unfold paidFraction
  ipra_rw [h,mul_zero] using [subst_integral,subst_normalize,ZT.subst_ofNat]
  exact zero_normalized _ _ hp (divisor_positive p m hp)

theorem live_entry (p J X m i v : PTm n)
    (live : Γ ⊢[PRAAx] neg (gradeInput (blockMap blockProduct p J X m) m ≐ zero))
    (hi : Γ ⊢[PRAAx] lt i m) (hv : Γ ⊢[PRAAx] lt v (pw p (entry J i))) :
    Γ ⊢[PRAAx] neg (entry (entry X i) v ≐ zero) := by
  ipra_enter [z] with [live,hi,hv]
  refine live.impE (prod_zero_of degreeBody hi ?_)
  rw [degree_body_at]
  refine (block_product_at _ _ _ _ _ hi).eqTrans (prod_zero_of degreeBody hv ?_)
  rw [degree_body_at]
  exact z

#print axioms paid_fraction_zero
#print axioms live_entry

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
