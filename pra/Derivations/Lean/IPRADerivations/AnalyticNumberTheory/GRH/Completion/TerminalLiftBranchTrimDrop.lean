import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingShortDrop
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchMask

/-! # The short columns of the terminal branch

No height below the cutoff k is kept. At all three kinds of places
the first k−1 target rows are therefore the next k−1 source rows.
Interlacing transfers this to a strict drop in every positive target
column of height at most k−1. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 36000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis.GaussianFillingBranch
  (shortDrop shortDrop_of_rows tightBlocks tightRows)
open LeanProofs.IPRA.Foundations
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchDiagramPrograms (input subst_input)
open TerminalGainCofinalSource (data)
open TerminalRateDiagramRows (rowProgram edgeRank blockWidth)
open TerminalRateHeckeBudget (cofinal_rank_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k i : PTm n}

theorem restricted_below (p a b j r u v w : PTm n) (hk : Γ ⊢[PRAAx] le one k)
    (hi : Γ ⊢[PRAAx] lt i (pred k)) :
    let x := pairT zero (pairT j (input k r u v w))
    let z := pairT p (ThreeBlocks.data a b x)
    Γ ⊢[PRAAx] inst2 lowerProgram i z ≐ inst2 rowProgram (succ i) z := by
  intro x z
  have low := lt_of_le_of_lt hi (Common.pred_lt (Common.pos_of_one_le hk))
  have eq (f : PTm 2) : Γ ⊢[PRAAx] inst2 (restrictedRows f) i x ≐ inst2 f (succ i) x :=
    ipra_chain [restricted_at f i zero j k r u v w,congrAdd (.eqRefl _) (kept_below r low),add_zero _]
  unfold lowerProgram rowProgram
  ipra_cases lt_or_le p a as [first,ge]
  · exact ipra_chain [ThreeBlocks.first _ _ _ i b x first, (eq _).wk,
      ← ThreeBlocks.first _ _ _ (succ i) b x first]
  · ipra_cases lt_or_le p (a+b) as [middle,last] with [ge]
    · exact ipra_chain [ThreeBlocks.middle _ _ _ i x ge middle,(eq _).wk.wk,
        ← ThreeBlocks.middle _ _ _ (succ i) x ge middle]
    · exact ipra_chain [ThreeBlocks.last _ _ _ i x last,(eq _).wk.wk,
        ← ThreeBlocks.last _ _ _ (succ i) x last]

theorem tight_blocks (M a b j r u v w : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let z := ThreeBlocks.data a b (pairT zero (pairT j (input k r u v w)))
    Γ ⊢[PRAAx] tightBlocks rowProgram lowerProgram M (pred k) z z := by
  dsimp only [tightBlocks,tightRows]
  ipra_enter [_hp,hi] with [hk] using [ThreeBlocks.subst_data,subst_inst2,subst_input]
  exact Order.le_of_eq (restricted_below _ _ _ _ _ _ _ _ hk hi)

theorem short_drop {Δ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Δ ⊢[PRAAx] shortDrop (targetDiagram s x t) (lastDiagram s x t) (slots s x t)
      (pred (data s x t one zero).rank) := by
  let j := monus (nearRank x) one
  have hk := (cofinal_rank_bounds s x t one zero srcF srcG large (le_refl one)).andE₁
  have size : Δ ⊢[PRAAx] lt (pred (data s x t one zero).rank) (edgeRank s x t j) :=
    lt_of_lt_of_le (Common.pred_lt (Common.pos_of_one_le hk)) (le_add_right _ _)
  exact shortDrop_of_rows (blockWidth s x t) (edgeRank s x t (nearRank x))
    (pred (edgeRank s x t (nearRank x))) size (interlace_places s x t j srcF srcG large)
    (tight_blocks _ _ _ _ _ _ _ _ hk)

#print axioms restricted_below
#print axioms tight_blocks
#print axioms short_drop

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
