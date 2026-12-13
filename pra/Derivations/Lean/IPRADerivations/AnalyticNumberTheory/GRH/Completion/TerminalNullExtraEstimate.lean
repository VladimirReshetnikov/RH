import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullExtraDetect

/-! Compare the Schur sum and the exponential terms computed in
the very same packet modulo p^(H+2). The comparison itself is only
required modulo p^(H+1), even after exponential division. -/

set_option autoImplicit false
set_option maxHeartbeats 2450000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open RationalSupMetric (rowDenominator)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
include g hp hI hs perm lim
variable (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (R i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)
include hb ok hi fits hq

theorem extra_column_estimate (S V r w : PTm 1)
    (layout : slotLayout a.Q b S V r ∈ theory M x)
    (cmp :
      let d := traceHeightSum V r r
      let T := clearRow R a.words
      let u := a.shift D I d w
      let H := rowOrder a.p u T i
      let Z := a.schurSum (succ H) b (a.weights (succ H) u T)
      ∀ l : PTm 1, lt l a.degree ∈ theory M x → (rem (entry Z l) (pw a.p (succ H)) ≐ zero) ∉ theory M x →
        a.columnComparison D I (theory M x) b S V r H (rowDenominator R a.words) (entry Z l)) :
    let d := traceHeightSum V r r
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees (entry R i) ∈ theory M x := by
  intro d
  let T := clearRow R a.words
  let u := a.shift D I d w
  let H := rowOrder a.p u T i
  have nil : Uses (theory M x) [] := by simp [Uses]
  have use := prepend hp (prepend hi (prepend hq nil))
  have den := close (maximal M x) use (clear_denominator R a.words i (item use 1))
  have nz := close (maximal M x) use (clear_value a.p R a.words i (item use 0) (item use 1) (item use 2)).andE₁
  obtain ⟨l,hl,live⟩ := a.extra_detect g hp b hb ok T i hi fits nz u
  have jet := a.of_column_comparison D I b S V r H _ _ hp layout (cmp l hl live)
  have result := a.of_replayed_jet g hp D I C hI hs perm lim (entry T i) d _ w _ nz live
    (replayedJet.change a D I den jet)
  have ctx := prepend result use
  exact close (maximal M x) ctx (estimate_of_clear _ _ _ _ _ _ _ _ _ _ _ _
    (item ctx 1) (item ctx 2) (item ctx 3) (item ctx 0))

#print axioms extra_column_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
