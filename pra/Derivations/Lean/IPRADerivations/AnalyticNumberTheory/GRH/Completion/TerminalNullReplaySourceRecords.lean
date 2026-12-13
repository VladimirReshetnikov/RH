import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplaySourceGrade
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceConstruction

/-! Compute the natural multiplier on the actual nested records.
The setup determines all slot bounds and the exponent is the original filling charge. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open Primes (prime)
open MinorSource (records sites targets width)
open MinorAxis (setup)
open TerminalJetResidueProducts (scaledCoordinates subst_scaledCoordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem stacked_layout (D E V G C m Q b : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q) :
    let T := records D E V G C m Q b
    Γ ⊢[PRAAx] slotLayout Q b (sites T D Q) (targets T D Q) (width D Q) :=
  MinorSource.coherent_layout _ _ zero _ _ _ _ _ _ shape
    (MinorSource.addressed_coherent _ _ zero _ _ _ _ _ (MinorSource.records_addressed _ _ _ _ _ _ _ _))

theorem charge_only (W D V Q b : PTm n) :
    Γ ⊢[PRAAx] GradeBudget.bill zero W zero one D V Q b Q ≐
      MinorBudget.total MinorBudget.chargeBody D W V Q := by
  unfold GradeBudget.bill
  ipra_rw [zero_mul,one_mul,zero_add]

theorem record_price (p W D E V G C m Q b : PTm n)
    (shape : Γ ⊢[PRAAx] setup (records D E V G C m Q b) D Q) :
    let T := records D E V G C m Q b
    Γ ⊢[PRAAx] price (powers p W Q b) (sites T D Q) (targets T D Q) (width D Q) ≐
      pw p (MinorBudget.total MinorBudget.chargeBody D W V Q) :=
  (power_grade p W Q b _ _ _ (stacked_layout _ _ _ _ _ _ _ _ shape)).eqTrans
    (congrAp2 powF ((GradeBudget.stack_total zero W zero one D E V G C m Q b b Q
      (le_refl b) shape (le_refl Q)).eqTrans (charge_only W D V Q b)) (.eqRefl _))

#print axioms stacked_layout
#print axioms charge_only
#print axioms record_price

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.ReplaySource
