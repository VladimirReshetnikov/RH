import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorAxisGrid

/-! Interpolate on the actual source horizon. Its retained list precedes the marked rows in the degree bound. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open MinorSubst (recoverBoth pairing nativeCoefficients interpolate_pairing transpose_pairing
  list_recovery)
open TerminalWeylCoefficientSplit (coefficientAgreement)
open TerminalFillingPaddedCoefficients (fillingGrid)
open TerminalFillingPolynomialRows (listHorizon commonHorizon coefficientTable)
open private common_bound_left reconstructed_table from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Filling.TerminalFillingGridReverse

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem recover_common (Y F G P b c r R T : PTm n)
    (h : let H := listHorizon F b r R
         let K := commonHorizon G P c r R T
         Γ ⊢[PRAAx] coefficientAgreement Y (MinorSubst.pairing (fillingGrid F b r R H)
           (fillingGrid G c r R K) R (succ H) (succ K)) (succ H) (succ K)) :
    let H := listHorizon F b r R
    let K := commonHorizon G P c r R T
    Γ ⊢[PRAAx] coefficientAgreement (recoverBoth Y H K)
      (MinorSubst.pairing (nativeCoefficients F b r R) (coefficientTable G c r R K) R (succ H) (succ K))
      (succ H) (succ K) := by
  have g := reconstructed_table _ _ _ _ _ (common_bound_left (Γ := Γ) G P c r R T)
  have a := interpolate_pairing _ _ _ _ _ _ _ h g
  have u := transpose_pairing _ _ _ _ _ _ a
  have v := interpolate_pairing _ _ _ _ _ _ _ u (list_recovery F b r R)
  exact transpose_pairing _ _ _ _ _ _ v

#print axioms recover_common

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorAxis
