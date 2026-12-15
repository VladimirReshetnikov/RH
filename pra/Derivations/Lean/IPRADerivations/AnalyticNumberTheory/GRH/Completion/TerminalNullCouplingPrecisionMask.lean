import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorMomentAlive
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.ScaleCancellation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReductionBasis
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingSumMask

/-! A reduced coordinate retains the required precision after scaling and
the degree test. A rejected term contributes zero to both sides. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst

open_ipra
open LeanProofs.IPRA.Analysis

export RationalPrimeDivisibility (coupling_precision)

open Primes (prime)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open RationalArithmetic (multiply)
open RationalDeterminantPrimeIntegral (integral)
open SpreadCodedPAdicIntegrality (sDivisible_mono)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem masked_precision (p k v c x y H d b j : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hc : Γ ⊢[PRAAx] integral p (multiply (natCode (pw p v)) c))
    (high : Γ ⊢[PRAAx] le (k+v) H)
    (red : Γ ⊢[PRAAx] rem x (pw p H) ≐ y) :
    Γ ⊢[PRAAx] agreesAt p k (onTarget d b j j (multiply c (natCode y)))
      (onTarget d b j j (multiply c (natCode x))) := by
  ipra_by_cases hit : le b d with *
  · have eq := agree_congr (natCode_congr red) (.eqRefl _) (agree_remainder p H x hp)
    refine agree_congr (onTarget_hit _ _ _ _ _ hit (.eqRefl _)).eqSymm
      (onTarget_hit _ _ _ _ _ hit (.eqRefl _)).eqSymm ?_
    exact coupling_precision p k v _ _ _ hp hc (sDivisible_mono hp high eq)
  exact agree_congr (onTarget_degree_miss _ _ _ _ _ hit).eqSymm
    (onTarget_degree_miss _ _ _ _ _ hit).eqSymm (agree_self _ _ _ hp)

#print axioms masked_precision

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst
