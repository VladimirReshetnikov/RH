import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesNetwork

/-! Two local sources of a coefficient factorization. An integral
multiple can have any prime-to-p denominator and a signed numerator.
A unit coordinate of low enough grade can also be divided out exactly. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open Primes (prime)
open RationalAlgebra (multiply_congr)
open RationalDeterminantPrimeIntegral (integral integral_multiply integral_normalize)
open RationalIntegerNormalization (normalize)
open RationalNormalForm (wellFormed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fraction_series_factor (p V D I g z c b : PTm n) (a : ZT n)
    (hp : Γ ⊢[PRAAx] prime p) (hb : Γ ⊢[PRAAx] le one b) (hu : Γ ⊢[PRAAx] neg (dvd p b))
    (hg : Γ ⊢[PRAAx] le g (V*I + V*D*c)) :
    Γ ⊢[PRAAx] seriesFactor p V D I g z c (normalize a b)
      (normalize (a * ZT.ofNat (pw p c * z)) b) := by
  refine .andI (integral_normalize _ _ _ hp hb hu) (.andI hg ?_)
  exact RationalNaturalFractions.multiply_normalized_nat _ _ _ hb

export RationalNaturalFractions (unitWeight subst_unitWeight)

theorem unit_series_factor (p V D I g z y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hz : Γ ⊢[PRAAx] le one z) (hu : Γ ⊢[PRAAx] neg (dvd p z))
    (hg : Γ ⊢[PRAAx] le g (V*I)) (hy : Γ ⊢[PRAAx] integral p y)
    (form : Γ ⊢[PRAAx] wellFormed y) :
    Γ ⊢[PRAAx] seriesFactor p V D I g z zero (unitWeight y z) y := by
  refine .andI (integral_multiply _ _ _ hp hy (integral_normalize _ _ _ hp hz hu))
    (.andI (le_trans hg (le_add_right _ _)) ?_)
  exact (RationalNaturalFractions.unit_weight_cancel y z hz form).eqTrans
    (multiply_congr (.eqRefl _) (RationalNaturalFractions.power_multiple_zero p z).eqSymm)

#print axioms fraction_series_factor
#print axioms unit_series_factor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
