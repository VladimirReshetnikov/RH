import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCommon
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalSignedCeiling
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleRates

/-! Compute the signed valuation table directly from the local
checks. Its extent and support use the same corrected norm as
the rank test and require no Archimedean budget parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 660000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.RationalPrimeProductHeight (signedBounds)
open RationalPrimeValuation (nonzero)
open TerminalLocalHeight (Chart)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalSourceCredit (count)
open TerminalSourceGain (copiesAt)
open TerminalSignedHeight (support)
open TerminalCorrectedPrice (capsAt)

variable {Γ : List (Fm PTm 1)}

variable (z : Chart) (s : SourceData)

def signedCutoff := support z.q z.clearing (z.extent s)

def signedTable (r : PTm 1) := capsAt s z.combined r z.clearing (z.extent s) (signedCutoff z s)

theorem signed_of_chart (r : PTm 1) (hn : Γ ⊢[PRAAx] nonzero z.q)
    (hp : Γ ⊢[PRAAx] z.places s r) :
    Γ ⊢[PRAAx] signedBounds (signedTable z s r) (signedCutoff z s) z.q z.clearing z.degree := by
  have h := TerminalLocalCells.checked _ _ _ _ _ _ _ _ _ hp
  have t := TerminalLocalFees.tests (copiesAt s r) z.charges z.A z.degree z.power
    z.basis z.action (count s) (signedCutoff z s) hn h
  exact TerminalCorrectedGain.signed (copiesAt s r) z.combined z.clearing z.q z.clearing
    z.degree (z.extent s) (signedCutoff z s) (var 0) (le_add_left _ _) t

/-- A derivation of the signed valuation bounds may use the full-rank
conclusion of the sample argument. Only the signed bounds enter the
product formula, so this interface also accepts a direct norm proof. -/
def PlaceProof (Δ : List (Fm PTm 1)) (s : SourceData) (a : TerminalCorrectedProducer.Input)
    (r : PTm 1) : Prop :=
  let b := a.chart r
  (Δ ⊢[PRAAx] a.field.full r) →
  (Δ ⊢[PRAAx] signedBounds (signedTable b s r) (signedCutoff b s) b.q b.clearing b.degree)

theorem signed_of_local (a : TerminalCorrectedProducer.Input) (r : PTm 1)
    (full : Γ ⊢[PRAAx] a.field.full r) (p : Γ ⊢[PRAAx] a.localTests r s) :
    let b := a.chart r
    Γ ⊢[PRAAx] signedBounds (signedTable b s r) (signedCutoff b s) b.q b.clearing b.degree := by
  intro b
  have hn := TerminalSignedCeiling.nonzero_of_rank a.field.F (a.field.H r) a.field.degree
    (scalar_rank a.field r full)
  exact signed_of_chart b s r hn (TerminalLocalConjugation.checked _ _ _ _ _ _ _ _ (a.finite_of_tests r s p))

theorem places_of_local (a : TerminalCorrectedProducer.Input) (r : PTm 1)
    (p : Γ ⊢[PRAAx] a.localTests r s) : PlaceProof Γ s a r :=
  fun full => signed_of_local s a r full p

#print axioms signed_of_chart
#print axioms signed_of_local

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
