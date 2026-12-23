import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSiteUnmarkedCharge
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPrimeStageNetwork
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullReplayStripGrade

/-! # Unmarked charges on either branch of a prime stage

The stage supplies the permutations and a positive number of routes.
At width equal to the rank, this is exactly the recorded filling cost. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 9000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage

open_ipra
open LeanProofs.IPRA.Foundations.PermutationIncidence (constantOn)
open ReducedResidues (partner_permutations)
open SiteRead (tableBounds unmarked_total)
open MinorBudget (total chargeBody)
open ReplayLinear (tariffsAt)
open Totient (phi)

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : PrimeStage n)

theorem unmarked_charge (S t V b : PTm n)
    (ok : Γ ⊢[PRAAx] a.valid)
    (off : Γ ⊢[PRAAx] constantOn a.marks (phi a.D) zero)
    (columns : Γ ⊢[PRAAx] tableBounds V t (phi a.D) b) :
    let A := a.network S t V b
    Γ ⊢[PRAAx] total chargeBody A.records (tariffsAt A b) V A.Q ≐ zero := by
  intro A
  have perm : Γ ⊢[PRAAx] A.permutation := by
    unfold valid at ok
    ipra_rcases ok as ⟨hp,nd,hD,_⟩
    exact partner_permutations a.p a.D (a.branch.gaps a.t) (a.branch.count a.t) hD hp nd
  have pos : Γ ⊢[PRAAx] le one A.r := by
    change Γ ⊢[PRAAx] le one (a.branch.count a.t)
    cases a.branch <;> exact Common.one_le_succ _
  exact unmarked_total perm pos off columns

#print axioms unmarked_charge

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.PrimeStage
