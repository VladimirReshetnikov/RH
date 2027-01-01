import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.QuadraticGridBound
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftAdjusted
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchCost

/-! # Rounding and integration costs for a lift

Each of f places contributes at most N² matrix entries to the grid
and at most N rows to the factorial estimate. Together these costs
fit in x^32, leaving all of the other x^50 for the coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftGridRoom

open_ipra
open LeanProofs.IPRA.Analysis.QuadraticGridBound (power)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank admissible_rank_bounds)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (cutoffFloor cofinal_guards)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchRowReserve (finalRank)
open TerminalGainCofinalSource (data)
open TerminalLiftBranchCost (final_square)
open TerminalLiftCredit (adjusted)
open TerminalRateHeckeBudget (full_count_twelfth)

variable {Γ : List (Fm PTm 1)}

theorem cofinal (s : Inputs) (x t B I M L J : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : let f := fullCount s.leftModulus x
          let N := finalRank (data s x t B zero).rank (adjusted s x t B I M L).k (auxiliaryRank x)
          Γ ⊢[PRAAx] le J (f*N*N)) :
    let f := fullCount s.leftModulus x
    let N := finalRank (data s x t B zero).rank (adjusted s x t B I M L).k (auxiliaryRank x)
    let H := two*succ (pw x (num 6))
    Γ ⊢[PRAAx] le (f*N + two*(H*J+one)) (pw x (num 50)) := by
  intro f N H
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  ipra_rcases cofinal_guards s x t floor as ⟨_,_,_,_,ax,ha,_⟩
  have hx : Γ ⊢[PRAAx] le (num 400) x :=
    le_trans (le_trans (by ipra_le!) ha) (le_trans (le_base_pw (Common.one_le_succ (num 2499))) ax)
  have pos := le_trans (Common.one_le_succ (num 399)) hx
  ipra_rcases admissible_rank_bounds x pos as ⟨_,hm,_,hr,_⟩
  have sq : Γ ⊢[PRAAx] le (N*N) (pw x (num 13)) :=
    final_square hx hr hm (Common.monus_le_self _ (nearRank x))
  have count := full_count_twelfth s x t srcF large
  exact le_trans (power (num 6) (le_trans (by ipra_le!) hx) count sq hj)
    (pw_le_pw_exp pos (by ipra_le!))

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftGridRoom
