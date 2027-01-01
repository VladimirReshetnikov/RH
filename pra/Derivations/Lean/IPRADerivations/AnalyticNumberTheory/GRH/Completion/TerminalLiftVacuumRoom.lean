import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.QuadraticExponentialBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftGridRoom
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateDiagramBlocks

/-! # A quadratic allowance for translated vacuum samples

Retain the square bound on the number of lifts until after squaring
the target rank. The resulting twelfth power, together with the
conductor bound, suffices for a quadratic cost in the total number
of coordinates. The analytic sample bound is a separate input. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftVacuumRoom

open_ipra
open LeanProofs.IPRA.Analysis.QuadraticExponentialBudget (square charge)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank admissible_rank_bounds)
open PrimeRemainderCofinalNearScale (cutoffFloor cofinal_guards)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalLiftBranchCost (rank_bound)
open TerminalRateDiagramRows (edgeRank)
open TerminalRateHeckeBudget (conductor_twelfth)

variable {Γ : List (Fm PTm 1)} {x t j C : PTm 1}

theorem size (s : Inputs) (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] le (num 1600) x := by
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) large
  ipra_rcases cofinal_guards s x t floor as ⟨_,_,_,_,ax,ha,_⟩
  exact le_trans (le_trans (by ipra_le!) ha) (le_trans (le_base_pw (Common.one_le_succ (num 2499))) ax)

theorem target_square (s : Inputs) (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts) :
    let N := edgeRank s x t (succ j)
    Γ ⊢[PRAAx] le (N*N) (pw x (num 12)) := by
  have hx := size s large
  have pos := le_trans (Common.one_le_succ (num 1599)) hx
  ipra_rcases admissible_rank_bounds x pos as ⟨_,hm,_,hr,_⟩
  exact square hx hm (rank_bound pos hr (Common.monus_le_self _ (nearRank x))
    (le_trans (Common.one_le_succ j) hj) hj)

def cost (s : Inputs) (x t j C : PTm 1) :=
  let N := edgeRank s x t (succ j)
  C * pw (conductor s.leftModulus x * (N*N) + one) two

theorem cost_bound (s : Inputs) (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hj : Γ ⊢[PRAAx] lt j (data s x t one zero).lifts) (hc : Γ ⊢[PRAAx] le C x) :
    Γ ⊢[PRAAx] le (cost s x t j C) (num 4*pw x (num 49)) :=
  charge (le_trans (Common.one_le_succ (num 1599)) (size s large)) hc
    (conductor_twelfth s x t large) (target_square s large hj)

#print axioms size
#print axioms target_square
#print axioms cost_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftVacuumRoom
