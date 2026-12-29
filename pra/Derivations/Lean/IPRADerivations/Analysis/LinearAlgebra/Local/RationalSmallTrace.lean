import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalReading

/-! # Detecting a small nonzero trace or trace gap

A positive integer below the modulus cannot vanish to the target
precision. For a difference only the size of the gap matters. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalMatrixValuation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalDeterminantPrimeIntegral (integral_add integral_negative)
open RationalDivision (subtract)
open RationalPrimeDivisibility (nat_integral natural_size reverse_agreement
  sDivisible_congr sDivisible_of_atLeast)
open RationalPrimeSumFloor (atLeast)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k r s : PTm n}

theorem small_nat_not_atLeast (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] le one r) (hb : Γ ⊢[PRAAx] lt r (pw p k)) :
    Γ ⊢[PRAAx] neg (atLeast p (ZT.ofNat k) (natCode r)) := by
  refine .impI ?_
  refine (Common.not_dvd_of_lt hr hb).wk.impE (dvd_congr (natural_size r) ?_)
  exact (sDivisible_of_atLeast (nat_integral p r hp.wk) Prf.hyp0).andE₂

theorem small_gap_not_atLeast (hp : Γ ⊢[PRAAx] prime p)
    (hr : Γ ⊢[PRAAx] lt r s) (hb : Γ ⊢[PRAAx] lt (monus s r) (pw p k)) :
    Γ ⊢[PRAAx] neg (atLeast p (ZT.ofNat k) (subtract (natCode r) (natCode s))) := by
  have pos := Common.one_le_monus_of_lt r s hr
  refine .impI ?_
  refine (Common.not_dvd_of_lt pos hb).wk.impE (dvd_congr (natural_size (monus s r)) ?_)
  refine (sDivisible_congr p k (RationalPrimeDivisibility.difference s r (le_of_lt hr.wk)) ?_).andE₂
  refine reverse_agreement hp.wk ?_
  exact sDivisible_of_atLeast
    (integral_add _ _ _ hp.wk (nat_integral p r hp.wk) (integral_negative _ _ hp.wk (nat_integral p s hp.wk)))
    Prf.hyp0

#print axioms small_nat_not_atLeast
#print axioms small_gap_not_atLeast

end LeanProofs.IPRA.Analysis.RationalMatrixValuation
