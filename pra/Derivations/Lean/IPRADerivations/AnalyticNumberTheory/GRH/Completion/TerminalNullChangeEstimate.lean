import IPRADerivations.Foundations.GeneratedModels.Derivations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChangeModel

/-! The prime-power estimate for a derivative row after signed straightening. -/

set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Foundations.GeneratedModels (of_derivation)
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory)
open TerminalModelNumerals (Generated)
open TerminalRateAccount (item)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open TerminalFillingTraceLabelCounts (traceHeightSum)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x)

include g hp hI hs perm lim hb ok hi fits

theorem changed_derivative_estimate (S V r w : PTm 1) (A : PTm 2) (s U : PTm 1) (G : PTm 2)
    (hq : nonzero (entry (a.changedRow A s (traceHeightSum V r r) U G) i) ∈ theory M x)
    (layout : slotLayout a.Q b S V r ∈ theory M x)
    (cmp :
      let d := traceHeightSum V r r
      let R := a.changedRow A s d U G
      let K := fillingMatrix A s d
      let F := jetFunctional d U G
      let J := commonWidth A s d a.fullWords
      let u := a.shift D I d w
      let H := rowOrder a.p u (clearRow R a.words) i
      ∀ l : PTm 1, lt l a.degree ∈ theory M x →
        ∃ (f : ZB) (y : PTm 1), a.readsProducts (theory M x) H b l f y ∧
          (let t := a.liftedSchur R f y
           dvd (pw a.p (succ H)) (pw a.p u * zabs t) ∉ theory M x →
             ∃ Z : PTm 3, a.changedColumns (theory M x) b S V r K Z J (pw a.p u) f y ∧
               a.poweredAction D I (theory M x) b S V r H F Z J)) :
    let d := traceHeightSum V r r
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees
      (entry (a.changedRow A s d U G) i) ∈ theory M x := by
  let d := traceHeightSum V r r
  let R := a.changedRow A s d U G
  refine a.lifted_gaussian_estimate g hp D I C hI hs perm lim b hb ok R i hi fits hq S V r w layout ?_
  intro d' u H l hl
  obtain ⟨f,y,read,step⟩ := cmp l hl
  refine ⟨f,y,read,?_⟩
  intro t survives
  obtain ⟨Z,cols,terms⟩ := step survives
  let F := jetFunctional d U G
  let K := fillingMatrix A s d
  let J := commonWidth A s d a.fullWords
  refine ⟨applyRows F Z J,?_,?_⟩
  · intro j hj live degree
    rw [apply_rows_at,slot_inst]
    exact a.powered_replay D I H _ hp hs.1 (terms j hj live degree)
  · have ctx := ipra_uses [(a.realized_changes g b S V r K Z J (pw a.p u) f y cols)]
    exact of_derivation ctx (a.change_jet_match b S V r a.pivotMatrix K Z a.fullWords J
      H (pw a.p u) f y F (item ctx 0))

#print axioms changed_derivative_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
