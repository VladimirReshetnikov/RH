import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullWordIntegralShift

/-! A common scalar that makes every summand integral also makes the normalized finite sum integral. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral integralTerms integral_sum)
open RationalSumLinearity (sum_homogeneous scaled_term)
open GaussianRationalSyntheticBounds (natCode)
open private integral_congr from
  IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalDeterminantPrimeIntegral

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem integral_of_scaled_terms (f : PTm 2) (p c N x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      integral (Syn.shift p) (multiply (Syn.shift c) (inst2 f (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] integral p (multiply c (RationalFiniteSum.sum f N x)) := by
  refine integral_congr _ (sum_homogeneous _ _ _ _).eqSymm (integral_sum _ _ _ _ hp ?_)
  unfold integralTerms
  ipra_enter [hi] using [subst_pairT]
  exact integral_congr _ (scaled_term _ _ _ _) (terms.allOpen.wk.impE hi)

theorem scaled_sum_integral (f : PTm 2) (p h N x : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (terms : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      integral (Syn.shift p) (multiply (Syn.shift (natCode (pw p h))) (inst2 f (var 0) (Syn.shift x))))) :
    Γ ⊢[PRAAx] integral p (multiply (natCode (pw p h)) (RationalFiniteSum.sum f N x)) :=
  integral_of_scaled_terms f p _ N x hp terms

#print axioms integral_of_scaled_terms
#print axioms scaled_sum_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
