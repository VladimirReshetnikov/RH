import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageFillingCost
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorBudgetTailPrice

/-! # Cancel the diagonal contribution against a multiplier

The diagonal depends on the recorded filling. The residual on the
right uses only the number of marked sites and the row bound.
The hypothesis on the valuation of the operator is separate. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 9400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.PermutationIncidence (exchangeFamily)
open RationalPrimeValuation (nonzero)
open SiteRead (tableBounds exactCounts fullLabels aligned)
open MinorSource (records width)
open MinorBudget (rowTotal tailTotal support_tail)
open SourceEvaluation (fillings)
open TerminalNullChoice.Stage (columnOffset)
open ModularArithmetic.OppositeResidueLists (minusList)
open PrimeRemainderPlaceWeights (offWeight)
open EvenPowerSupport (supportTable supportCount)
open ClassOneMarks (markedCount subst_markedCount)
open Totient (phi)

variable {Γ : List (Fm PTm 1)} (a : PrimeStage 1)

theorem adjusted_cost (S t V G Z d X i U J k r : PTm 1) (L : PTm 2)
    (j M cost other : PTm 1) (W : ZT 1)
    (ok : Γ ⊢[PRAAx] a.valid)
    (hq : Γ ⊢[PRAAx] lt two a.q) (rows : Γ ⊢[PRAAx] minusList a.q a.places)
    (hit : Γ ⊢[PRAAx] dvd a.q (pw a.p (succ (two*j))+one))
    (marks : Γ ⊢[PRAAx] a.marks ≐ supportTable a.p a.q (succ (two*j)) a.D M)
    (columns : Γ ⊢[PRAAx] tableBounds V t (phi a.D) a.rank)
    (hist : Γ ⊢[PRAAx] exactCounts V a.counts (phi a.D) a.rank)
    (sel : Γ ⊢[PRAAx] aligned a.marks U J k (phi a.D) r) :
    let A := a.network S t V a.rank
    let T := records A.records (fullLabels t A.Q) V G Z t A.Q a.rank
    let F := fillings T A.records A.Q
    let R := A.changedRow F (width A.records A.Q) d X L
    let diag := ZT.ofNat (rowTotal U V J k A.Q) - ZT.ofNat (rowTotal a.marks V J k A.Q)
    let singleton := a.x*a.b*markedCount a.q a.D a.marks
    let B := columnOffset a.m a.h a.j a.g
    let B₀ := supportCount a.p a.q (succ (two*j)) a.D M
    (Γ ⊢[PRAAx] A.permutation) →
    (Γ ⊢[PRAAx] exchangeFamily A.forward a.marks U A.Q A.r) →
    (Γ ⊢[PRAAx] lt i A.words) →
    (Γ ⊢[PRAAx] nonzero (entry R i)) →
    (Γ ⊢[PRAAx] zle (diag + ZT.ofNat (singleton + cost)) (W + ZT.ofNat other)) →
    (Γ ⊢[PRAAx] zle (ZT.ofNat (a.fillingCost S t V + cost) - W)
      (ZT.ofNat (r*(offWeight a.x a.N a.b+B)*B₀+other))) := by
  intro A T F R diag singleton B B₀ perm swap hi nz op
  have bound := a.charge_of_nonzero S t V G Z d X i U J k r L columns hist sel perm swap hi nz
  unfold valid at ok
  ipra_rcases ok as ⟨_,_,_,_,_,_,_,hm,hh,room,_,_⟩
  have bill : Γ ⊢[PRAAx] tailTotal a.marks a.counts r a.rank A.Q ≐
      singleton + r*(offWeight a.x a.N a.b+B)*B₀ := by
    unfold singleton
    ipra_rw [marks] using [MinorBudget.subst_tailTotal,subst_markedCount]
    exact support_tail _ _ _ _ _ _ hq rows hit hm hh room
  change Γ ⊢[PRAAx] zle (ZT.ofNat (a.fillingCost S t V))
    (diag + ZT.ofNat (tailTotal a.marks a.counts r a.rank A.Q)) at bound
  ipra_zle zsl bound + zsl op with -natEq bill

#print axioms adjusted_cost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
