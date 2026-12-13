import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetDetection
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullJetResidue

/-! The signed expansion of one coordinate can be chosen after seeing the model and the precision. Only its minimum degree and the upper bound on its factorial loss are fixed. -/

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

def jetExpansion (Ω : Set (Fm PTm 1)) (p H b cost a : PTm 1) : Prop :=
  ∃ (negative imag : Bool) (F d T N y L : PTm 1) (G : ZB),
    let D := traceHeightSum (inst1 F y) (inst1 d y) (inst1 d y)
    columnsLabelRange (inst1 F y) (inst1 d y) (inst1 N y) ∈ Ω ∧
    le D (inst1 T y) ∈ Ω ∧ lt D (pw p L) ∈ Ω ∧ le b D ∈ Ω ∧ le (inst1 N y*L) cost ∈ Ω ∧
    (a ≐ signedResidue negative (pw p (succ H)) (zabs (fillingJet imag F d T N G y))) ∈ Ω

theorem expansion_zero (p X w b cost a : PTm 1)
    (hp : prime p ∈ theory M x) (hx : le one X ∈ theory M x)
    (low : lt (monus p one*(w+val p X+cost)) b ∈ theory M x)
    (jet : jetExpansion (theory M x) p (val p (pw p w*X)) b cost a) :
    (a ≐ zero) ∈ theory M x := by
  obtain ⟨neg,im,F,d,T,N,y,L,G,labels,radix,small,degree,loss,eq⟩ := jet
  have tail := prepend degree (prepend loss (prepend eq (by simp [Uses] : Uses (theory M x) [])))
  have jetData := prepend labels (prepend radix (prepend small tail))
  have use := prepend hp (prepend hx (prepend low jetData))
  apply close (maximal M x) use
  have he := val_p_factor p X w (item use 0) (item use 1)
  have lt' := lt_of_le_of_lt (mul_le_mul_left (monus p one)
    (le_congr (congrAdd he.eqSymm (.eqRefl _)) (.eqRefl _)
      (add_le_add_left (w+val p X) (item use 7)))) (item use 2)
  have order := low_order p X w _ (inst1 N y) L (item use 0) (item use 1)
    (lt_of_lt_of_le lt' (item use 6))
  exact (item use 8).eqTrans (signed_filling_residue neg im F d T N G p L _ y
    (item use 0) (item use 3) (item use 4) (item use 5) order.andE₁)

#print axioms expansion_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
