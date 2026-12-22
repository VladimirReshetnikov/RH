import IPRADerivations.Analysis.LinearAlgebra.Determinants.SpecialMatrices.RationalDiagonalLogBound

/-! Entrywise rational caps give logarithmic bounds for every power. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open RationalArithmetic (multiply)
open RationalPrimeValuation (nonzero value value_multiply)
open Primes (prime)

export RationalDiagonalBounds (factor_cap)
export RationalDiagonalLogBound (logBound log_of_cap log_of_factors replicated_log_of_cap)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem factor_valuation (p q z : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] nonzero q) (hz : Γ ⊢[PRAAx] nonzero z) :
    Γ ⊢[PRAAx] nonzero (multiply q z) ⋏
      ZT.eq (value p (multiply q z)) (value p q + value p z) :=
  value_multiply p q z hp hq hz

#print axioms factor_valuation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
