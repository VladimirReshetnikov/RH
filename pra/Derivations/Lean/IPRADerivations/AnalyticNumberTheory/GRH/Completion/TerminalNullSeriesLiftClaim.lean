import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftValued
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesLiftScaled

/-! The quotients for all active degrees fit in one primitive recursive table. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open Primes (prime)
open TerminalFillingKronecker (totalDegree)
open private degreeBody degree_body_at from IPRADerivations.Foundations.KroneckerSubstitution
open RationalNormalForm (wellFormed)
variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem priced_input_claim {Δ : List (Fm PTm 1)} (p V D I N A B m G Z C b z : PTm 1)
    (hp : Δ ⊢[PRAAx] prime p) (ha : Δ ⊢[PRAAx] xiIntegralInputs p N A B m)
    (hb : Δ ⊢[PRAAx] lt b m) (hz : Δ ⊢[PRAAx] lt z (succ N))
    (form : Δ ⊢[PRAAx] wellFormed (tableItem A b z))
    (fit : Δ ⊢[PRAAx] priceFits p V D I (tableItem G b z) (tableItem Z b z)
      (tableItem C b z) (tableItem A b z)) :
    Δ ⊢[PRAAx] inputClaim p V D I A G Z C (unitTable A (scaledTable p Z C N m) N m) b z := by
  unfold inputClaim
  ipra_rw [unit_table_at A (scaledTable p Z C N m) N m b z hb hz,
    scaled_table_at p Z C N m b z hb hz] using [subst_seriesFactor,subst_unitWeight]
  have h := (xi_integral_at p N A B m b ha hb).andE₁
  exact priced_series_factor p V D I _ _ _ _ hp
    (TerminalJetExponential.read p (entry A b) (succ N) z h hz) form fit

#print axioms priced_input_claim

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
