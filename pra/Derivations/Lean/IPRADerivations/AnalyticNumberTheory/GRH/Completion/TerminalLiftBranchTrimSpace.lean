import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTrimBlocks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchMask

/-! # Space for removing the leading rows of the target diagram

The final rank increases by at least two. After the restriction removes
one dimension, every column still has a spare row. Even without that
stronger gap the target has room for the first k − 1 rows. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis.GaussianFillingBranch (dimensionsAtLeast dimensionsAtLeast_diagram
  spareRow spareRow_diagram)
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces auxiliary_rank_positive)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalRateDiagramRows (edgeRank rowData blockWidth)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

theorem target_dimensions_at_least :
    Γ ⊢[PRAAx] dimensionsAtLeast (targetDiagram s x t) (slots s x t)
      (pred (data s x t one zero).rank) :=
  dimensionsAtLeast_diagram lowerProgram (fullCount s.leftModulus x) (blockWidth s x t)
    (edgeRank s x t (monus (nearRank x) one)) (rowData s x t (monus (nearRank x) one))
    (le_trans (Common.predecessor_le _) (le_trans (le_add_right _ _)
      (Common.le_pred_of_lt (last_room s x t))))

theorem target_rank_gap (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let m := nearRank x
    Γ ⊢[PRAAx] lt (edgeRank s x t (monus m one)) (pred (edgeRank s x t m)) := by
  intro m
  let gap := num 5*auxiliaryRank x+one
  let r := edgeRank s x t (monus m one)
  have pos : Γ ⊢[PRAAx] le one m := pw_one_le Common.one_le_two _
  have hm := (eq_add_of_le pos).eqTrans ((add_comm _ _).eqTrans (succ_eq_add_one _).eqSymm)
  have step : Γ ⊢[PRAAx] r + gap ≐ edgeRank s x t m :=
    (add_assoc _ _ _).eqTrans (congrAdd (.eqRefl _)
      ((succ_mul _ _).eqSymm.eqTrans (congrMul hm.eqSymm (.eqRefl _))))
  have two_le : Γ ⊢[PRAAx] le two gap := le_congr (succ_eq_add_one one).eqSymm (.eqRefl _)
    (add_le_add_right one (Common.one_le_mul (num 5) _ (Common.one_le_succ _) (auxiliary_rank_positive large)))
  exact Common.le_pred_of_lt (le_congr ((add_succ r one).eqTrans
    (congrSucc (succ_eq_add_one r).eqSymm)) step (add_le_add_left r two_le))

theorem target_spare_row (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] spareRow (targetDiagram s x t) (slots s x t) :=
  spareRow_diagram lowerProgram (fullCount s.leftModulus x) (blockWidth s x t)
    (rowData s x t (monus (nearRank x) one)) (target_rank_gap s x t large)

#print axioms target_dimensions_at_least
#print axioms target_rank_gap
#print axioms target_spare_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
