import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetDetection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetDeficit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetDenominator

/-! The signed expansion of one coordinate can be chosen after seeing the model and the precision. The common denominator is kept on the jet side, so its valuation need not be zero. -/

set_option autoImplicit false
set_option maxHeartbeats 1450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetResidueProducts (zeroCoordinates)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open Valuation (val)
open TerminalJetDivisibility (fillingJet)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V}

def jetExpansion (Ω : Set (Fm PTm 1)) (p H b cost W a : PTm 1) : Prop :=
  le one W ∈ Ω ∧ ∃ (negative imag : Bool) (F d T N y L : PTm 1) (G : ZB),
    let D := traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)
    columnsLabelRange (inst1 F y) (inst1 d y) (inst1 N y) ∈ Ω ∧
    le D (inst1 T y) ∈ Ω ∧ lt D (pw p L) ∈ Ω ∧ le b D ∈ Ω ∧ le (inst1 N y*L) cost ∈ Ω ∧
    (a ≐ signedResidue negative (pw p (succ H)) (zabs (fillingJet imag F d T N G y)*W)) ∈ Ω

theorem expansion_zero (p X w b cost W a : PTm 1)
    (hp : prime p ∈ theory M x) (hx : le one X ∈ theory M x)
    (low : lt (monus p one*(w+val p X+cost)) (b+monus p one*val p W) ∈ theory M x)
    (jet : jetExpansion (theory M x) p (val p (pw p w*X)) b cost W a) :
    (a ≐ zero) ∈ theory M x := by
  obtain ⟨hW,neg,im,F,d,T,N,y,L,G,labels,radix,small,degree,loss,eq⟩ := jet
  have tail := prepend degree (prepend loss (prepend eq (prepend hW
    (by simp [Uses] : Uses (theory M x) []))))
  have jetData := prepend labels (prepend radix (prepend small tail))
  have use := prepend hp (prepend hx (prepend low jetData))
  apply close (maximal M x) use
  have he := val_p_factor p X w (item use 0) (item use 1)
  have lo := lt_congr (congrMul (.eqRefl _) (congrAdd he.eqSymm (.eqRefl _))) (.eqRefl _) (item use 2)
  have order := lower_deficit p _ (val p W) b cost _ (inst1 N y) L
    (item use 0) (item use 6) (item use 7) lo
  exact (item use 8).eqTrans (signed_denominator_residue neg im F d T N G p L _ y W
    (item use 0) (item use 9) (item use 3) (item use 4) (item use 5) order)

#print axioms expansion_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
