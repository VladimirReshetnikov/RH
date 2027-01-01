import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchHookProfile
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRowReserve

/-! # A common interval of slots in the final restricted diagram

At a multiple of the rank increment, the gap between the two flat
rows contains at least the reduced half-gap. Both lengths are
independent of the place, and even the longer row fits inside the
width allocated to each place. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 33000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open PrimeRemainderAdmissibleRanks (auxiliaryRank nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchLiftDiagrams (half_gap_paid laterColumns)
open TerminalGainCofinalSource (data geometry)
open TerminalRateDiagramRows (blockWidth rowData)
open TerminalRateHeckeBudget (cofinal_rank_bounds)
open private size from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainArchRowReserve

variable {n : ℕ} {Γ : List (Fm PTm n)} {m r : PTm n}

theorem step_gap (j : PTm n) (hr : Γ ⊢[PRAAx] le (num 4) r) :
    let d := num 5*r+one
    let i := j*d
    (Γ ⊢[PRAAx] lt i (pred (m*d))) →
    (Γ ⊢[PRAAx] le (flatRow m r (succ i)+reducedHalfGap r) (flatRow m r i)) := by
  intro d i hi
  refine le_congr (.eqRefl _) (flat_gap hr hi).eqSymm (add_le_add₂ (le_refl _) ?_)
  rw [flat_at]
  have e : Γ ⊢[PRAAx] rem i d ≐ zero := by
    have hi' : Γ ⊢[PRAAx] i ≐ zero+d*j := (mul_comm j d).eqTrans (zero_add _).eqSymm
    exact (congrAp2 remF hi' (.eqRefl d)).eqTrans ((Division.rem_add_mul _ _ _).eqTrans (rem_zero _))
  unfold columns
  have one := (congrMul (eqb_of_eq e) (.eqRefl (reducedHalfGap r))).eqTrans (one_mul _)
  exact le_congr one (.eqRefl _) (le_add_right _ _)

theorem flat_bound (i : PTm n) (hr : Γ ⊢[PRAAx] le (num 4) r) (hm : Γ ⊢[PRAAx] le m r) :
    let g := pw r (num 8)
    Γ ⊢[PRAAx] le (flatRow m r i) (g*g) := by
  intro g
  have upper : Γ ⊢[PRAAx] le (laterColumns r) (two*g) := Common.monus_le_self _ _
  have count := le_trans (Γ := Γ) (Common.monus_le_self (monus m one) (quo i (num 5*r+one)))
    (Common.monus_le_self _ _)
  have a := Common.mul_le_mul count upper
  have b : Γ ⊢[PRAAx] le (eqb (rem i (num 5*r+one)) zero*reducedHalfGap r) g :=
    le_congr (.eqRefl _) (one_mul _) (Common.mul_le_mul (Common.eqb_le_one _ _) (Common.monus_le_self _ _))
  refine le_trans (add_le_add₂ a b) (le_trans ?_ (half_gap_paid m r hr hm))
  ipra_le!

variable {Δ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

theorem target_flat (p i : PTm 1)
    (hk : Δ ⊢[PRAAx] le one (data s x t one zero).rank) :
    let k := (data s x t one zero).rank
    let m := nearRank x
    let z := pairT p (rowData s x t (monus m one))
    Δ ⊢[PRAAx] inst2 lowerProgram (pred (k+i)) z ≐ flatRow m (auxiliaryRank x) i :=
  block_flat_read _ _ _ _ _ _ _ _ hk

theorem target_width (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    let m := nearRank x
    let r := auxiliaryRank x
    let g := pw r (num 8)
    Δ ⊢[PRAAx] le m r ⋏ le (num 4) r ⋏ le (g*g) (blockWidth s x t) := by
  intro m r g
  let k := (data s x t one zero).rank
  have hk := (cofinal_rank_bounds s x t one zero srcF srcG large (le_refl _)).andE₁
  ipra_rcases geometry s x t one zero srcF srcG large (le_refl _) as ⟨hx,hr,sq,cap,hb,_,_,high⟩
  have bounds := size x m r k hx hr sq cap
  have xr := le_trans (le_base_pw (by ipra_le!)) high
  have pos := le_trans hk (le_add_right k (m*(num 5*r+one)))
  have reserve := le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right (g*g) pos))
    (le_trans bounds.andE₂ hb)
  refine .andI (le_trans bounds.andE₁ xr) (.andI (le_trans hx xr) (le_trans reserve ?_))
  have hx' := le_trans (Common.one_le_succ (num 3)) hx
  have wide := Common.one_le_mul _ _ Common.one_le_two hx'
  unfold blockWidth
  exact le_congr (one_mul _) (mul_assoc _ _ _) (mul_le_mul_right _ wide)

#print axioms step_gap
#print axioms flat_bound
#print axioms target_flat
#print axioms target_width

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
