import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexExceptions
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleSignedFrame

/-! # Use the original charge table with the graph proof

The cutoff uses the determinant of the original action and is
independent of which local bases certify the charges. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 9700

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex

open_ipra
open LeanProofs.IPRA.Analysis
open RationalGraphColumns (divisor)
open RationalGreedySubspaceSelection (greedyBasis greedyRank)
open RationalLocalClearing (allBudgets)
open RationalMatrixAlgebra (matMul)
open RationalSymmetricFactorization (symmetric positivePivots)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalCorrectedGram (Data)
open TerminalGainPrice (at_variable)
open TerminalIndexSplit (graphPrice)
open TerminalIndexStack (MixedData needed powerBasis all_mixed)
open TerminalLatticeSample (charges cutoff withBasis)
open TerminalOriginalPrimeExponent (SourceData)

variable {Γ : List (Fm PTm 1)} (s : SourceData) (P τ h k : PTm 1) (G V : PTm 2) (a : Data 1)

def readings (W L r : PTm 1) (c : MixedData 2) :=
  needed s P τ h r G V a W L (cutoff s P τ h k r a G V) (var 0) c

theorem graph_places (W L r : PTm 1) (c : MixedData 2)
    (hm : Γ ⊢[PRAAx] le one a.degree) (hr : Γ ⊢[PRAAx] le r a.columnCount)
    (hc : Γ ⊢[PRAAx] charges s h k)
    (price : Γ ⊢[PRAAx] graphPrice s τ h (divisor W L r) (var 0))
    (source : Γ ⊢[PRAAx] readings s P τ h k G V a W L r c) :
    Γ ⊢[PRAAx] (withBasis s P τ h k r a G V (powerBasis a.degree)).localTests r s := by
  unfold charges at hc
  ipra_rcases hc as ⟨digits,width,high,lifts,pos⟩
  have cap := TerminalIndexEffective.bound s P τ h k digits width high lifts pos
  have localData := all_mixed s P τ h r G V a W L (cutoff s P τ h k r a G V) (var 0) c
    (by simpa only [at_variable] using hm) (by simpa only [at_variable] using hr)
    (by simpa only [at_variable] using price) source
  exact TerminalEffectiveColumns.checked s P τ h k r _ _ _ _ _ _ _ cap localData

theorem selected_places (U : PTm 2) (R H L N m b y : PTm 1) (c : MixedData 2)
    (sym : Γ ⊢[PRAAx] symmetric H m) (piv : Γ ⊢[PRAAx] positivePivots H m)
    (hN : Γ ⊢[PRAAx] le one N)
    (tests : Γ ⊢[PRAAx] allBudgets U R L N m b y (price (sourceIndex s) s.placeCount h))
    (hm : Γ ⊢[PRAAx] le one a.degree) (hc : Γ ⊢[PRAAx] charges s h k) :
    let B := greedyBasis U H N m b y τ
    let r := greedyRank U H N m b y τ
    let W := matMul R B L m r
    (Γ ⊢[PRAAx] le r a.columnCount) →
    (Γ ⊢[PRAAx] readings s P τ h k G V a W L r c) →
    (Γ ⊢[PRAAx] (withBasis s P τ h k r a G V (powerBasis a.degree)).localTests r s) := by
  intro B r W hr src
  exact graph_places s P τ h k G V a W L r c hm hr hc
    (selected_values s τ h U R H L N m b y sym piv hN tests) src

#print axioms graph_places
#print axioms selected_places

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex
