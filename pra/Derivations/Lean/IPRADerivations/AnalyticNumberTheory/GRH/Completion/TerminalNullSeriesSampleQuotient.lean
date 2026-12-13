import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleRoute
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftClaim

/-! The exact quotient by the charged pairing is available over the
rationals even when its denominator is divisible by the prime. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open RationalArithmetic (multiply subst_multiply select_zero select_one)
open RationalAlgebra (multiply_congr)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalNormalForm (wellFormed)
open RationalIntegerNormalization (subst_normalize)
open RationalAlgebra (multiply_associative)
open Primes (prime)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem quotient_ratio (p V D I g z c y : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (form : Γ ⊢[PRAAx] wellFormed y)
    (hz : Γ ⊢[PRAAx] le one z) (hg : Γ ⊢[PRAAx] le g (V*I + V*D*c)) :
    Γ ⊢[PRAAx] ratioFactor p V D I g z c (unitWeight y (pw p c * z)) y := by
  have pos := pw_one_le (le_trans Common.one_le_two hp.andE₁) c
  have h := series_cancel_unit p (pw p c * z) (Common.one_le_mul _ _ pos hz)
  unfold seriesNumber at h
  ipra_rw [pw_zero,one_mul] at h using [subst_normalize,ZT.subst_ofNat,subst_multiply]
  refine .andI hg ?_
  exact ((multiply_associative _ _ _).eqTrans
    ((multiply_congr (.eqRefl _) h).eqTrans
      (RationalSumConstants.multiply_one_right _ form))).eqSymm

theorem quotient_input_ratio {Δ : List (Fm PTm 1)} (p V D I N A m G Z C b z : PTm 1)
    (hp : Δ ⊢[PRAAx] prime p)
    (hb : Δ ⊢[PRAAx] lt b m) (hz : Δ ⊢[PRAAx] lt z (succ N))
    (form : Δ ⊢[PRAAx] wellFormed (tableItem A b z))
    (pos : Δ ⊢[PRAAx] le one (tableItem Z b z))
    (grade : Δ ⊢[PRAAx] le (tableItem G b z) (V*I + V*D*tableItem C b z)) :
    Δ ⊢[PRAAx] inputRatio p V D I A G Z C (unitTable A (scaledTable p Z C N m) N m) b z := by
  unfold inputRatio
  ipra_rw [unit_table_at A (scaledTable p Z C N m) N m b z hb hz,
    scaled_table_at p Z C N m b z hb hz] using [subst_ratioFactor,subst_unitWeight]
  exact quotient_ratio _ _ _ _ _ _ _ _ hp form pos grade

#print axioms quotient_ratio
#print axioms quotient_input_ratio

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
