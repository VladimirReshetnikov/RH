import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBinaryInterval
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftTargetGap
import IPRADerivations.Foundations.BlockMidpoint
import IPRADerivations.Foundations.EighthPowerRoom

/-! # Fitting the binary tests into the restricted diagram

Use the rank increment at the midpoint of the lift chain. The rows
immediately before and after this height have common lengths at all
places. The gap pays for the entire rectangle of tests. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 45000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.Occupancy (decreasing)
open FinalLevelPlaceCount (fullCount)
open GaussianFillingBinary (lower_decreasing)
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)
open TerminalRateDiagramRows (blockWidth edgeRank rowData)
open TerminalRateHeckeBudget (cofinal_rank_bounds)

variable {Δ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

def midOffset (m r : PTm 1) := quo m two*(num 5*r+one)

theorem target_interval (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hm : Δ ⊢[PRAAx] le (num 4) (nearRank x)) :
    let k := (data s x t one zero).rank
    let m := nearRank x
    let r := auxiliaryRank x
    let i := midOffset m r
    let h := succ (pred (k+i))
    let endSlot := flatRow m r (succ i)+two*m*r*(m*r)
    Δ ⊢[PRAAx] le endSlot (blockWidth s x t) ⋏ lt h (edgeRank s x t (monus m one)) ⋏
      le (two*m*r) h ⋏ le (h+two*(m*r)) (pred (edgeRank s x t m)) ⋏ le endSlot (flatRow m r i) := by
  intro k m r i h endSlot
  have hk := (cofinal_rank_bounds s x t one zero srcF srcG large (le_refl _)).andE₁
  ipra_rcases target_width s x t srcF srcG large as ⟨mr,hr,wide⟩
  ipra_rcases Foundations.BlockMidpoint.bounds k r hm (le_refl (num 5*r+one)) as ⟨head,hi,space,step⟩
  have cap := Foundations.EighthPowerRoom.room m r hr mr
  have fits : Δ ⊢[PRAAx] le endSlot (flatRow m r i) :=
    le_trans (add_le_add₂ (le_refl _) cap) (step_gap (quo m two) hr step)
  have e := Common.pos_of_one_le (le_trans hk (le_add_right k i))
  exact .andI (le_trans fits (le_trans (flat_bound i hr mr) wide))
    (.andI (lt_congr e (.eqRefl _) hi) (.andI (le_congr (.eqRefl _) e head)
      (.andI (le_congr (congrAdd e (.eqRefl _)) (.eqRefl _) space) fits)))

theorem target_interval_at (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    {p : PTm 1} (hp : Δ ⊢[PRAAx] lt p (fullCount s.leftModulus x)) (i : PTm 1) :
    let k := (data s x t one zero).rank
    let m := nearRank x
    let r := auxiliaryRank x
    let j := monus m one
    let z := pairT p (rowData s x t j)
    Δ ⊢[PRAAx] decreasing lowerProgram (edgeRank s x t j) z ⋏
      inst2 lowerProgram (succ (pred (k+i))) z ≐ flatRow m r (succ i) ⋏
      inst2 lowerProgram (pred (k+i)) z ≐ flatRow m r i := by
  intro k m r j z
  have hk := (cofinal_rank_bounds s x t one zero srcF srcG large (le_refl _)).andE₁
  have e : Δ ⊢[PRAAx] succ (pred (k+i)) ≐ pred (k+succ i) :=
    (Common.pos_of_one_le (le_trans hk (le_add_right k i))).eqSymm.eqTrans
      ((congrPred (add_succ k i)).eqTrans (pred_succ _)).eqSymm
  exact .andI (lower_decreasing (interlace_places s x t j srcF srcG large) hp)
    (.andI ((congrInst2 _ e (.eqRefl _)).eqTrans (target_flat s x t p (succ i) hk))
      (target_flat s x t p i hk))

#print axioms target_interval
#print axioms target_interval_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
