import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingClassCover

/-! # The maximal-level cover at a cofinal cutoff

The two source hypotheses and the lift rank bound supply the
numerical estimates. Neither principal level actions nor a level
certificate are needed for the maximal-level calculation. -/

set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 58000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel

open_ipra
open FinalLevelPlaceCount (fullCount)
open OrdinaryMovingTrace (classCover class_cover)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal cofinal_cutoff_bounds)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalNullChoice.Stage (liftRank lift_rank_bound)

theorem ordinary_bounds {Γ : List (Fm PTm 1)} (s : Inputs) (X t U : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) X)
    (rank : Γ ⊢[PRAAx] le U (two*liftRank X (nearRank X))) :
    Γ ⊢[PRAAx] le (num 62501) X ⋏ le s.twist X ⋏ le one (conductor (num 18480) X) ⋏
      le (fullCount (num 18480) X) (pw X (num 12)) ⋏ le U (pw X (num 7)) := by
  ipra_rcases scale_bounds s X t srcF large as ⟨hx,hd,hf⟩
  have hp := (cofinal_cutoff_bounds s X t srcF srcG (le_trans (le_add_right _ _) large)).andE₂.andE₁
  have hu := le_trans rank (lift_rank_bound X (le_trans (by ipra_le!) hx))
  have e : Γ ⊢[PRAAx] conductor s.leftModulus X ≐ conductor (num 18480) X := congrMul orig (.eqRefl _)
  refine .andI hx (.andI hd (.andI (le_congr (.eqRefl _) e hp) (.andI ?_ hu)))
  unfold fullCount
  ipra_rw [←e] using [Totient.phi]
  exact hf

theorem maximal_classes {Γ : List (Fm PTm 1)} (s : Inputs) (X t : PTm 1)
    (Y L mask : PTm 2) (N U D x i : PTm 1)
    (orig : Γ ⊢[PRAAx] s.leftModulus ≐ num 18480)
    (res : Γ ⊢[PRAAx] rem s.twist (num 18480) ≐ num 9239)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) X)
    (rank : Γ ⊢[PRAAx] le U (two*liftRank X (nearRank X))) :
    Γ ⊢[PRAAx] classCover Y L mask N s.twist X U D x i := by
  ipra_rcases ordinary_bounds s X t U orig srcF srcG large rank as ⟨hx,hd,hp,hf,hu⟩
  exact class_cover Y L mask N s.twist X U D x i res hx hd hp hf hu

theorem maximal_classes_closed (s : Inputs) (X t : PTm 1)
    (Y L mask : PTm 2) (N U D x i : PTm 1) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
      (s.leftModulus ≐ num 18480 ⟶ rem s.twist (num 18480) ≐ num 9239 ⟶
        source s.leftModulus s.twist ⟶ source s.rightModulus s.twist ⟶
        le (cutoffWithPrincipal s t) X ⟶ le U (two*liftRank X (nearRank X)) ⟶
        classCover Y L mask N s.twist X U D x i) := by
  refine closeUniv 1 ?_
  ipra_enter [orig,res,srcF,srcG,large,rank]
  exact maximal_classes s X t Y L mask N U D x i orig res srcF srcG large rank

#print axioms ordinary_bounds
#print axioms maximal_classes
#print axioms maximal_classes_closed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftLevel
