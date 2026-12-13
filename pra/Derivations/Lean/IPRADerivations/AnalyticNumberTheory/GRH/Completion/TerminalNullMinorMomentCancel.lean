import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentNormalize

/-! Detect nonvanishing before multiplication by a common mass,
allowing a power of the prime as the normalization factor. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr multiply_associative multiply_commutative)
open GaussianRationalSyntheticBounds (natCode natCode_multiply)
open SpreadCodedPAdicIntegrality (sDivisible sDivisible_congr)
open Primes (prime)
open RationalPrimeValuation (nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem preserve_obstruction (p u K z w t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] z ≐ natCode (pw p u * t))
    (h : Γ ⊢[PRAAx] w ≐ natCode t)
    (live : Γ ⊢[PRAAx] neg (sDivisible p K w)) :
    Γ ⊢[PRAAx] neg (sDivisible p (u+K) z) := by
  have base := (visible_integral p t hp).andE₁
  have iv := (sDivisible_congr p zero (natural_real t) base).andE₁
  refine .impI (live.wk.impE (sDivisible_congr p K h.wk.eqSymm (.andI iv.wk ?_)))
  exact dvd_congr (numerator_nat t).eqSymm (scaled_reflect p u K z t hp.wk hz.wk Prf.hyp0)

theorem unscale_sum (p u K x r w t : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] multiply r x ≐ natCode (pw p u * t))
    (h : Γ ⊢[PRAAx] w ≐ natCode t)
    (live : Γ ⊢[PRAAx] neg (sDivisible p K w)) :
    Γ ⊢[PRAAx] nonzero x ⋏ neg (sDivisible p (u+K) (multiply r x)) := by
  have ne := preserve_obstruction p u K _ w t hp hz h live
  exact .andI (TerminalIndexedFactors.factors r x (natural_nonzero _ _ _ _ hp hz ne)).andE₂ ne

#print axioms preserve_obstruction
#print axioms unscale_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorMoment
