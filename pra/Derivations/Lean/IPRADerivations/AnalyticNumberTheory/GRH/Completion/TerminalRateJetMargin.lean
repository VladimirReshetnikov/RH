import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeCofinalMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateJetPrice

/-! # The principal mesh absorbs the error of the reciprocal jet price

The sum of the jet orders is at most the place count times the base.
The rank is at most x⁶ and the strict binary length of the base is
at least 34. These estimates pay for errors at precision 1/x⁶, which
also covers the harmonic endpoint correction at the principal mesh. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open LeanProofs.IPRA.Foundations.StrictBinaryLength (le_two_pow_strictBinaryLength)
open FinalLevelPlaceCount (fullCount cofinal_count_bounds full_count_eq)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeRemainderPlaceWeights (offWeight)
open QuarticTaylorBudgets (strictBinaryLength)
open TerminalGainArchActualPrice (meshFloor)
open TerminalGainCofinalSource (data geometry)
open TerminalRateJetPrice (weight)

variable {Γ : List (Fm PTm 1)}

theorem jet_mesh_room (s : Inputs) (x t B p T M : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B)
    (mesh : Γ ⊢[PRAAx] le (meshFloor s x t) M) :
    let z := data s x t B p
    Γ ⊢[PRAAx] le one (pw x (num 6)) ⋏ le (pw x (num 6)) M ⋏
      le (num 128*T*z.rank*weight s x t) (pw x (num 6)*arch T z.placeCount z.lifts z.base) := by
  intro z
  let b := z.base
  let f := fullCount s.leftModulus x
  let u := length z.places
  let w := offWeight x z.far b
  ipra_rcases geometry s x t B p srcF srcG large hB as ⟨hx₄,_,_,_,hb,hw,wide,_⟩
  have hx := le_trans (Common.one_le_succ (num 3)) hx₄
  have base : Γ ⊢[PRAAx] le b M :=
    le_trans (le_congr (one_mul b) (.eqRefl _) (mul_le_mul_right b hx))
      (le_trans (le_add_right _ _) mesh)
  have later : Γ ⊢[PRAAx] le (pw x (num 6)) M :=
    le_trans (pw_le_pw_exp hx (by ipra_le!)) (le_trans hb base)
  refine .andI (pw_one_le hx _) (.andI later ?_)
  have hu : Γ ⊢[PRAAx] le u f := (cofinal_count_bounds s x t large srcF.andE₁ six).andE₂
  have total : Γ ⊢[PRAAx] le (u*b+monus f u*w) (f*b) := by
    ipra_le! with [mul_le_mul_left (monus f u) hw,congrMul (eq_add_of_le hu) (.eqRefl b)]
  have bound : Γ ⊢[PRAAx] le (weight s x t) (z.placeCount*b) :=
    le_congr (.eqRefl _) (congrMul (full_count_eq _ _ srcF.andE₁ six) (.eqRefl b)) total
  have hm : Γ ⊢[PRAAx] le one z.lifts := pw_one_le Common.one_le_two _
  have hj : Γ ⊢[PRAAx] le (num 12) (strictBinaryLength b) :=
    le_trans (by ipra_le!) (le_of_pw_two_le (le_trans wide (le_two_pow_strictBinaryLength b)))
  have digits : Γ ⊢[PRAAx] le (num 128) (strictBinaryLength b*strictBinaryLength b) :=
    le_trans (by ipra_le 16) (Common.mul_le_mul hj hj)
  have cap := rank_sixth s x t B p srcF srcG large hB
  exact le_congr (by ipra_ring) (by unfold arch b; ipra_ring)
    (mul_le_mul_left T (Common.mul_le_mul (Common.mul_le_mul cap bound) (Common.mul_le_mul hm digits)))

#print axioms jet_mesh_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
