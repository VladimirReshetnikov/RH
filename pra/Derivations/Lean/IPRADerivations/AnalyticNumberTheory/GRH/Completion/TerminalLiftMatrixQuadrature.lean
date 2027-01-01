import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftEdgeRestriction
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftPolynomialWidths
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftQuadrature

/-! # From a square sample to one polynomial matrix comparison

Use the control program at the given digit of the path. The index
selects both the inclusion and the correct pair of path widths. -/

set_option autoImplicit false
set_option maxHeartbeats 4700000
set_option maxRecDepth 88000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit.Samples

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Signum (sg_succ)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalArithmetic (select_one)
open RationalMonicMatrixTerms (matrixAt subst_matrixAt)
open TerminalLiftBranchCost (pathWidths path_width)
open TerminalLiftKernel (Program)
open TerminalLiftPayload.Family (info observationInput)
open TerminalLiftTuple (edge)
open TerminalRowGramVariation (entriesClose subst_entriesClose)
open TerminalTraceGram (Data)

variable {Γ : List (Fm PTm 1)} (b : Samples) (s : Inputs) (x t D : PTm 1)

theorem matrix_close (F : Program) (B K L W τ a J R i l h U : PTm 1) (d : Data 1)
    (A T p j Q C m z E : PTm 1) (radix : PTm 2)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hw : Γ ⊢[PRAAx] W ≐ one) (hj : Γ ⊢[PRAAx] lt j (nearRank x))
    (hm : Γ ⊢[PRAAx] le one m) (he : Γ ⊢[PRAAx] le one E)
    (coeff : Γ ⊢[PRAAx] C ≐ restrictEdge j Q (edgeProfile s x t) (seedColumn s x t) m) :
    let y := (adjusted s x t B D K L).y
    let o := observationInput τ a x J R y i l h U (info d A T (var 0))
    let e := edge radix o p j
    let r := edgeWidth s x t j
    let n := entry (pathWidths s x t) (succ j)
    let k := entry (pathWidths s x t) j
    (Γ ⊢[PRAAx] entriesClose (matrixAt Q r r m z) (b.square s x t D j e o) r r one
      (squarePrecision s x t j E)) →
    (Γ ⊢[PRAAx] entriesClose (matrixAt C n k m z) (inst2 (b.startJet s x t D W F) e o) n k one E) := by
  intro y o e r n k near
  have act := b.startJet_read s x t D F B K L j e τ a J R i l h U d A T srcF srcG six large hj
    (fst_pair _ _) W hw
  have dim := path_width s x t srcF six large
  have out := (dim (succ j) hj).eqTrans ((select_one _ _ _ (sg_succ j)).eqTrans (levelWidth_succ s x t j))
  unfold n k
  ipra_rw [coeff,out,dim j (le_of_lt hj),act] using [subst_entriesClose,subst_matrixAt]
  exact restrict_error s x t j Q m z _ E srcF srcG six large hj hm he near

#print axioms matrix_close

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit.Samples
