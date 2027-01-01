import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchHook
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchInterlacing

/-! # Reading the hook multiplicities from the restricted rows

In the target diagram the row at index `k-1+i` is row `i` after
removing the first `k-1` rows. The gap to the next row counts
exactly the columns of height `i+1` in this smaller partition.
Even the last rows above the previous lift rank are included. -/

set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Foundations
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchDiagramPrograms (input rows)
open TerminalGainArchLiftDiagrams (size laterColumns)
open TerminalGainCofinalSource (data geometry)
open TerminalRateDiagramRows (rowData)
open TerminalRateHeckeBudget (cofinal_rank_bounds)
open private tall_row from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchKept

variable {n : ℕ} {Γ : List (Fm PTm n)} {k m r i : PTm n}

def flatRow (m r i : PTm n) :=
  let d := num 5*r+one
  monus (monus m one) (quo i d)*laterColumns r + eqb (rem i d) zero*reducedHalfGap r

private theorem remaining (hi : Γ ⊢[PRAAx] lt i (pred (m*(num 5*r+one)))) :
    let d := num 5*r+one
    let j := monus m one
    Γ ⊢[PRAAx] monus j (quo i d) ≐
      monus j (quo (succ i) d) + eqb (rem (succ i) d) zero := by
  intro d j
  have pos := le_trans (Common.one_le_succ _) (le_trans hi (Common.predecessor_le _))
  have step := lt_of_le_of_lt hi (Common.pred_lt (Common.pos_of_one_le pos))
  have hd : Γ ⊢[PRAAx] d ≐ succ (num 5*r) := (succ_eq_add_one _).eqSymm
  have upper := Division.quo_lt_of_lt_mul hd (lt_congr (.eqRefl _) (mul_comm _ _) step)
  have top : Γ ⊢[PRAAx] le (quo (succ i) d) j :=
    le_congr (.eqRefl _) ((monus_succ m zero).eqTrans (congrPred (monus_zero m))).eqSymm
      (Common.le_pred_of_lt upper)
  have low := le_trans (Division.quo_mono hd (le_succ_self i)) top
  apply add_left_cancel (a := quo i d)
  refine (eq_add_of_le low).eqSymm.eqTrans ((eq_add_of_le top).eqTrans ?_)
  exact (congrAdd (Totient.quo_succ_readback i d) (.eqRefl _)).eqTrans (by ipra_ring)

theorem flat_gap (hr : Γ ⊢[PRAAx] le (num 4) r)
    (hi : Γ ⊢[PRAAx] lt i (pred (m*(num 5*r+one)))) :
    Γ ⊢[PRAAx] flatRow m r i ≐ flatRow m r (succ i) + inst2 flatMultiplicity i r := by
  rw [flat_at]
  unfold flatRow columns
  refine (congrAdd (congrMul (remaining hi) (.eqRefl _)) (.eqRefl _)).eqTrans ?_
  ipra_lc natEq (congrMul (.eqRefl (eqb (rem (succ i) (num 5*r+one)) zero))
    (eq_add_of_le (later_width r hr)))

theorem flat_read (e h : Bool) (m i a b w : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let z := pairT zero (pairT (monus m one) (input k r a b w))
    Γ ⊢[PRAAx] inst2 (restrictedRows (rows e h)) (pred (k+i)) z ≐ flatRow m r i := by
  intro z
  have high := le_add_right (Γ := Γ) k i
  have pos := Common.pos_of_one_le (le_trans hk high)
  refine (restricted_at (rows e h) _ _ _ _ _ _ _ _).eqTrans ?_
  have stay : Γ ⊢[PRAAx] kept k r (k+i) ≐
      eqb (rem (monus (k+i) k) (num 5*r+one)) zero*reducedHalfGap r :=
    IntervalBranch.of_le _ _ high
  have fixed : Γ ⊢[PRAAx] kept k r (succ (pred (k+i))) ≐
      eqb (rem i (num 5*r+one)) zero*reducedHalfGap r := by
    ipra_rw [pos.eqSymm,stay,add_monus' i k] using [subst_kept]
  refine congrAdd ?_ fixed
  refine (congrInst2 _ pos.eqSymm (.eqRefl _)).eqTrans
    ((TerminalGainArchDiagramPrograms.read _ _ _ _ _ _ _ _ _ _).eqTrans
      ((tall_row r _ _ _ hk high).eqTrans ?_))
  ipra_rw [add_monus' i k]

theorem block_flat_read (p A B m i a b w : PTm n) (hk : Γ ⊢[PRAAx] le one k) :
    let z := pairT zero (pairT (monus m one) (input k r a b w))
    Γ ⊢[PRAAx] inst2 lowerProgram (pred (k+i)) (pairT p (ThreeBlocks.data A B z)) ≐
      flatRow m r i := by
  intro z
  unfold lowerProgram
  ipra_cases lt_or_le p A as [lo,ge] with [hk]
  · exact (ThreeBlocks.first _ _ _ _ _ _ lo).eqTrans (flat_read _ _ _ _ _ _ _ hk)
  · ipra_cases lt_or_le p (A+B) as [mi,hi] with [hk,ge]
    · exact (ThreeBlocks.middle _ _ _ _ _ ge mi).eqTrans (flat_read _ _ _ _ _ _ _ hk)
    · exact (ThreeBlocks.last _ _ _ _ _ hi).eqTrans (flat_read _ _ _ _ _ _ _ hk)

theorem target_multiplicity {Δ : List (Fm PTm 1)} (s : Inputs) (x t p i : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hi : Δ ⊢[PRAAx] lt i (pred (nearRank x*(num 5*auxiliaryRank x+one)))) :
    let k := (data s x t one zero).rank
    let z := pairT p (rowData s x t (monus (nearRank x) one))
    Δ ⊢[PRAAx] inst2 lowerProgram (pred (k+i)) z ≐
      inst2 lowerProgram (pred (k+succ i)) z + inst2 flatMultiplicity i (auxiliaryRank x) := by
  intro k z
  have hk := (cofinal_rank_bounds s x t one zero srcF srcG large (le_refl _)).andE₁
  ipra_rcases geometry s x t one zero srcF srcG large (le_refl _) as ⟨hx,_,_,_,_,_,_,high⟩
  have hr : Δ ⊢[PRAAx] le (num 4) (auxiliaryRank x) :=
    le_trans hx (le_trans (le_base_pw (by ipra_le!)) high)
  refine Prf.eqTrans (block_flat_read _ _ _ _ _ _ _ _ hk) ((flat_gap hr hi).eqTrans ?_)
  exact congrAdd (block_flat_read _ _ _ _ _ _ _ _ hk).eqSymm (.eqRefl _)

#print axioms remaining
#print axioms flat_gap
#print axioms flat_read
#print axioms block_flat_read
#print axioms target_multiplicity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
