import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSeriesSampleData

/-! For network data it suffices to bound the original supported linear cells. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalFillingKronecker (labelRange)
open Primes (prime)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)

def rawCells (T D I P u : PTm 1) (V : PTm 2) (E : PTm 1) (X : PTm 2)
    (c F R : PTm 1) (Z : PTm 2) (t i r H L K : PTm 1) (Ω : Set (Fm PTm 1)) : Prop :=
  a.cellPolynomials Ω T u D I V E (a.sampleGammas E X c F t) R Z t i r H
    (a.gradeGrid D I F L t E) (a.pairingGrid P F L t E) K

theorem network_cells (g : Generated M x) (T D I P u : PTm 1) (V : PTm 2) (E : PTm 1) (X : PTm 2)
    (c F R : PTm 1) (Z : PTm 2) (t i r H L K : PTm 1)
    (hp : prime a.p ∈ theory M x) (hD : le one D ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (hf : labelRange F t a.r ∈ theory M x)
    (data : ∀ y : PTm 1, lt y (size a) ∈ theory M x →
      a.networkSampleData (theory M x) D I P (inst2 V y (var 0)) E (inst2 X y (var 0))
        c F R (inst2 Z y (var 0)) t i L K)
    (raw : rawCells a T D I P u V E X c F R Z t i r H L K (theory M x)) :
    polynomialSamples a T u (a.networkSampleProgram D I P V E X c F R Z t i r H L K)
      (seriesCount a.p E R t (succ (H*E+i)) H) (theory M x) := by
  let Q := a.pairingGrid P F L t E
  refine a.sample_polynomials g T D I P u V E (a.sampleGammas E X c F t) (chosenExponents a.edges F t)
    R Z t i r H (a.gradeGrid D I F L t E) Q K (a.sampleQuotients E X c F t Q K) hp hD ?_ raw
  intro y hy
  rw [a.sample_gammas_at, a.sample_quotients_at]
  exact a.network_sample_data D I P _ E _ c F R _ t i L K hp perm hf (data y hy)

#print axioms network_cells

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.Blend
