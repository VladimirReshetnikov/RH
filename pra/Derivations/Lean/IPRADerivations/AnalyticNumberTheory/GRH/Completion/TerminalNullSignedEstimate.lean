import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSignedExtra

/-! A signed comparison suffices for the local estimate. Both the
survival condition and the congruence use the exact sum of integer
products, at a single fixed replay for all determinants and series. -/

set_option autoImplicit false
set_option maxHeartbeats 2150000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at weightedCoordinate
  coordinateBody coordinate_body_at)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Primes (prime)
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_scale)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_of_eq' dvd_mul')
open RationalSupMetric (denominatorOf)
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open TerminalJetExponential (scales)
open RationalPrimeValuation (nonzero)
open TerminalFillingTraceLabelCounts (traceHeightSum)
open RationalSupMetric (rowDenominator)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1)
    (g : Generated M x) (hp : prime a.p ∈ theory M x)
    (D I C : PTm 1) (hI : le I D ∈ theory M x) (hs : scales a.p D I C ∈ theory M x)
    (perm : a.permutation ∈ theory M x) (lim : a.limited ∈ theory M x)
    (b : PTm 1) (hb : le b a.N ∈ theory M x) (ok : a.valid (theory M x))
    (R i : PTm 1) (hi : lt i a.words ∈ theory M x)
    (fits : tupleFits a.Q a.base a.records i ∈ theory M x) (hq : nonzero (entry R i) ∈ theory M x)

include g hp hI hs perm lim hb ok hi fits hq

theorem signed_column_estimate (S V r w : PTm 1)
    (layout : slotLayout a.Q b S V r ∈ theory M x)
    (cmp :
      let d := traceHeightSum V r r
      let u := a.shift D I d w
      let H := rowOrder a.p u (clearRow R a.words) i
      ∀ l : PTm 1, lt l a.degree ∈ theory M x →
        let t := a.signedSchur (succ H) b R l
        dvd (pw a.p (succ H)) (pw a.p u * zabs t) ∉ theory M x →
        ∃ G : PTm 2,
          (∀ j : PTm 1, lt j (slotTerms b S V r) ∈ theory M x →
            a.replayedCoefficient D I (theory M x) H (inst2 G j (var 0))) ∧
          matchesSignedJet a.p H (pw a.p u) (rowDenominator R a.words)
            (slotJet a.Q b S V r G) t ∈ theory M x) :
    let d := traceHeightSum V r r
    clearedEstimate a.p a.J D I C d (slotCost a.p a.Q b d) w a.fees (entry R i) ∈ theory M x := by
  refine a.extra_column_estimate g hp D I C hI hs perm lim b hb ok R i hi fits hq S V r w layout ?_
  intro d T u H Z l hl live
  have nz : neg (rem (entry Z l) (pw a.p (succ H)) ≐ zero) ∈ theory M x := live
  have data := prepend hp (prepend hl (by simp [Uses] : Uses (theory M x) []))
  have use := prepend nz data
  have survive := close (maximal M x) use (a.signed_schur_live H b u R l
    (item use 1) (item use 2) (item use 0))
  obtain ⟨G,rows,eq⟩ := cmp l hl survive
  have ctx := prepend eq data
  exact ⟨G,rows,close (maximal M x) ctx (a.signed_schur_match H b u R l _
    (item ctx 1) (item ctx 2) (item ctx 0))⟩

#print axioms signed_column_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
