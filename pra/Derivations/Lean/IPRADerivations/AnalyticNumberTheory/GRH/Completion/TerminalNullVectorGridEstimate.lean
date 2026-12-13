import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVectorGridWeighted

/-! A sufficient test for the derivative bound, with arbitrary working
width. Use the same vector matrix for all coordinates. One adaptive
evaluation per coordinate pays for coefficient comparison. The row
tests still concern only the supported indices of the specified degree. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open Primes (prime)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open HeckeColengthResidueSums (scalarVector)
open GaussianRationalSyntheticBounds (natCode natCode_congr)
open SpreadCodedPAdicIntegrality (sDivisible_mono)
open VectorJet (sourceColumn slotColumn project reverse_agreement nat_integral)
open RationalArithmetic (multiply)
open RationalFiniteFubini (column)
open SpreadCodedPAdicIntegrality (sDivisible_congr_exp)
open FamilyNetwork
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x)

include g hp hI hs perm lim hb ok hi fits

theorem derivative_estimate (S V r w : PTm 1) (A : PTm 2) (s U : PTm 1) (G : PTm 2)
    (hq : nonzero (entry (a.changedRow A s (traceHeightSum V r r) U G) i) ∈ theory M x)
    (layout : slotLayout a.Q b S V r ∈ theory M x)
    (J : PTm 1)
    (wide : le (commonWidth A s (traceHeightSum V r r) a.fullWords) J ∈ theory M x)
    (cmp :
      let d := traceHeightSum V r r
      let R := a.changedRow A s d U G
      let F := jetFunctional d U G
      let u := a.shift D I d w
      let H := rowOrder a.p u (clearRow R a.words) i
      let k := succ H + guardDigits a.p F J
      let P := H + depth k J zero
      ∃ B : PTm 3, tests a (theory M x) k P b S V r A s B J (pw a.p u) ∧
        VectorJet.rows a (theory M x) b S V r F B J) :
    let d := traceHeightSum V r r
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees
      (entry (a.changedRow A s d U G) i) ∈ theory M x := by
  let d := traceHeightSum V r r
  let R := a.changedRow A s d U G
  let F := jetFunctional d U G
  let K := fillingMatrix A s d
  let h := rowOrder a.p (a.shift D I d w) (clearRow R a.words) i
  obtain ⟨B,cols,prices⟩ := cmp
  refine a.projected_precision_estimate g hp D I C hI hs perm lim b hb ok R i hi fits hq
    (depth (succ h + guardDigits a.p F J) J zero) S V r w layout ?_
  intro _ u H P l hl _ _
  let Z := project B l
  let Y := dividedMatrix a.Q b V r Z
  refine ⟨applyRows F Y J,?_,?_⟩
  · intro j hj live degree
    rw [apply_rows_at,slot_inst]
    have terms := a.action_of_prices D I b S V r P F Z J hp
      (VectorJet.row_prices a b l S V r F B J hp hl prices)
    have act := a.ordinary_to_powered D I b S V r P F Z J terms
    exact a.powered_replay D I P _ hp hs.1 (act j hj live degree)
  · have limit : le (depth (succ H + guardDigits a.p F J) J zero) (succ P) ∈ theory M x :=
      close (maximal M x) (by simp [Uses] : Uses (theory M x) [])
        (le_trans (le_add_left _ _) (le_succ_self _))
    have bound := weighted a g hp ok H P b l S V r hl A s B F J _ limit cols
    have err := a.weight_errors g H P b l S V r K Y F J (pw a.p u) bound
    have eq := a.wider_pairing g A s d U G J wide (a.projectedLift P b l) (var 0)
    have ctx := prepend hp (prepend eq (prepend err (by simp [Uses] : Uses (theory M x) [])))
    exact close (maximal M x) ctx (a.paired_jet_match b S V r K Y J H (pw a.p u)
      (a.projectedLift P b l) (var 0) F (item ctx 0) R (item ctx 1) (item ctx 2))

#print axioms derivative_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.VectorGrid
