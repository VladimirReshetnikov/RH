import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTrimDegree
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchTrimProfile
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchTrimSpace

/-! # Counting the boxes that enter the terminal branching denominator

After the first k−1 rows the target has the same profile at every
place. The final rank gap allows that profile to be padded to a
whole number of blocks less one row. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis.GaussianFillingBranch (trim trim_degree_le)
open LeanProofs.IPRA.Combinatorics.Occupancy (suffixRows)
open LeanProofs.IPRA.Foundations
open FinalLevelPlaceCount (fullCount)
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalDiagramRadix (diagramDegree)
open TerminalGainArchDiagramPrograms (input subst_input)
open TerminalGainCofinalSource (data geometry)
open TerminalRateDiagramRows (edgeRank blockWidth)
open TerminalRateHeckeBudget (cofinal_rank_bounds)

variable {n : ℕ} {Γ : List (Fm PTm n)} {k : PTm n}

theorem target_suffix (M A B m r a b w : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let z := ThreeBlocks.data A B (pairT zero (pairT (monus m one) (input k r a b w)))
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift M) ⟶
      suffixRows lowerProgram flatProgram (Syn.shift (pred k))
        (Syn.shift (pred (m*(num 5*r+one)))) (pairT (var 0) (Syn.shift z)) (Syn.shift (pairT m r))) := by
  dsimp only [suffixRows]
  ipra_enter [_hj,_hi] with [hk] using [ThreeBlocks.subst_data,subst_inst2,subst_input]
  have step := Common.pos_of_one_le hk
  refine Prf.eqTrans (congrInst2 lowerProgram ?_ (.eqRefl _))
    ((block_flat_read _ _ _ _ _ _ _ _ hk).eqTrans (flat_program_at _ _ _).eqSymm)
  exact ipra_chain [← pred_succ _,congrPred (succ_add _ _).eqSymm,
    congrPred (congrAdd step.eqSymm (.eqRefl _))]

variable {Δ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

theorem trim_degree (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let k := (data s x t one zero).rank
    let d := slots s x t
    Δ ⊢[PRAAx] le (diagramDegree (trim (targetDiagram s x t) d (pred k)) d)
      (tallBoxes k (nearRank x) (auxiliaryRank x) (fullCount s.leftModulus x)) := by
  intro k d
  let m := nearRank x
  let r := auxiliaryRank x
  let D := num 5*r+one
  have hk := (cofinal_rank_bounds s x t one zero srcF srcG large (le_refl _)).andE₁
  have hm : Δ ⊢[PRAAx] le one m := pw_one_le Common.one_le_two _
  have hw := Common.one_le_mul m D hm (le_add_left _ _)
  have gap : Δ ⊢[PRAAx] lt (edgeRank s x t (monus m one)) (pred (k+m*D)) :=
    target_rank_gap s x t large
  have hN : Δ ⊢[PRAAx] le (edgeRank s x t (monus m one)) (pred k + pred (m*D)) := by
    have pad := Common.pos_of_one_le (le_trans hw (le_add_left _ k))
    ipra_le! with [gap,pad,Common.pos_of_one_le hk,Common.pos_of_one_le hw]
  ipra_rcases geometry s x t one zero srcF srcG large (le_refl _) as ⟨hx,_,_,_,_,_,_,high⟩
  have hr : Δ ⊢[PRAAx] le (num 4) r :=
    le_trans hx (le_trans (le_base_pw (by ipra_le!)) high)
  refine le_trans ?_ (le_trans (mul_le_mul_left _ (flat_total hr hm)) (flat_boxes _ _ _ _ hk))
  exact trim_degree_le (blockWidth s x t) (pred (edgeRank s x t m)) hN
    (target_suffix _ _ _ _ _ _ _ _ hk)

#print axioms target_suffix
#print axioms trim_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
