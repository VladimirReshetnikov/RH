import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesMixedPrevious

/-! Euler marking preserves prime integrality on the full array. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open Primes (prime)
open TerminalJetExponential (coefficients subst_coefficients)
open RationalDeterminantPrimeIntegral (integral integral_multiply integral_normalize subst_integral)
open RationalArithmetic (multiply subst_multiply)
open RationalPolynomialPowers (powerPrefix subst_powerPrefix power subst_power)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem mark_word_integral (p A N : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] coefficients p A (succ N)) :
    Γ ⊢[PRAAx] coefficients p (markWord A N) (succ N) := by
  unfold coefficients
  ipra_enter [hi] with [hp,ha] using [Fermat.subst_prime,subst_entry,subst_markWord,subst_coefficients]
  ipra_rw [mark_word_at _ _ _ hi] using [subst_integral]
  exact integral_multiply _ _ _ hp (integral_normalize _ _ _ hp (le_refl _) (ValuationMul.not_dvd_one hp.andE₁))
    (TerminalJetExponential.read _ _ _ _ ha hi)

theorem marked_integral (p A N K k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (ha : Γ ⊢[PRAAx] coefficients p A (succ N)) (hk : Γ ⊢[PRAAx] le k N) :
    Γ ⊢[PRAAx] integral p (entry (markedPower A N K K) k) := by
  have step : Γ ⊢[PRAAx] le (pred K) K := by
    ipra_cases (zero_or_succ K) as [hz,hs]
    · ipra_rw [hz,pred_zero]
      exact le_refl _
    exact le_congr (.eqRefl _) hs.eqSymm (le_succ_self _)
  have pr := TerminalJetExponential.integral_prefix p A N K (pred K) hp ha step
  have h := TerminalJetExponential.integral_product _ _ _ _ _ hp pr (mark_word_integral _ _ _ hp ha)
  exact TerminalJetExponential.read _ _ _ _ h (Common.lt_succ_of_le (le_trans hk (le_add_left _ _)))

#print axioms mark_word_integral
#print axioms marked_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
