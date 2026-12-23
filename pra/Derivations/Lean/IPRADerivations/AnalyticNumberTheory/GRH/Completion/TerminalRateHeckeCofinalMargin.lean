import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeCubicMargin
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicDyadicEndpoint

/-! # Cubic margin at the ordinary cutoff

At the near cutoff the rank is at most x⁶ and the selected base is at
least x¹²⁴. This leaves room for 384 units of the common scale per rank.
The harmonic estimate covers the extra endpoint in the upper quotient. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open LeanProofs.IPRA.Foundations.CubicQuotient (upper)
open HarmonicUpper (log_digits_with_endpoint)
open PrimeRemainderAdmissibleRanks (auxiliaryRank admissible_rank_bounds)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open QuarticTaylorBudgets (strictBinaryLength strictBinaryLength_positive)
open SpreadWeightLogNear (far_cutoff_guards)
open TerminalGainCofinalSource (data geometry placeCount_positive)
open TerminalRateClearing (denominator exact_scale)
open private rank_bounds from IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeBudget

variable {Γ : List (Fm PTm 1)}

theorem cofinal_rank_bounds (s : Inputs) (x t B p : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s x t B p
    Γ ⊢[PRAAx] le one z.rank ⋏ le (auxiliaryRank x) (two*z.rank) ⋏ le x (z.lifts*z.lifts) := by
  intro z
  ipra_rcases geometry s x t B p srcF srcG large hB as ⟨hx₄,_,sq,_,_,_,_,high⟩
  have hx := le_trans (Common.one_le_succ (num 3)) hx₄
  have mCap := Common.le_of_sq_le (le_trans sq (mul_le_mul_right x hx₄))
  have ranks := rank_bounds x z.lifts (auxiliaryRank x) hx₄ mCap high
  exact .andI ranks.andE₁ (.andI ranks.andE₂ (admissible_rank_bounds x hx).andE₁)

theorem rank_sixth (s : Inputs) (x t B p : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s x t B p
    Γ ⊢[PRAAx] le z.rank (pw x (num 6)) := by
  intro z
  ipra_rcases geometry s x t B p srcF srcG large hB as ⟨hx₄,hr,_,hk,_⟩
  have hx := le_trans (Common.one_le_succ (num 3)) hx₄
  have kBound : Γ ⊢[PRAAx] le z.rank (num 4*pw x (num 5)) := by
    ipra_le sl hk + sl hr + sl (pw_one_le hx (num 5))
  exact le_trans kBound (le_congr (mul_comm _ _) (pw_succ x (num 5)).eqSymm
      (mul_le_mul_left (pw x (num 5)) hx₄))

theorem base_rank_room (s : Inputs) (x t B p : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s x t B p
    Γ ⊢[PRAAx] le (num 384*z.rank) z.base := by
  intro z
  ipra_rcases geometry s x t B p srcF srcG large hB as ⟨hx₄,_,_,_,hb,_⟩
  have hx := le_trans (Common.one_le_succ (num 3)) hx₄
  have k₆ := rank_sixth s x t B p srcF srcG large hB
  have c : Γ ⊢[PRAAx] le (num 384) (pw x (num 5)) :=
    le_trans (show Γ ⊢[PRAAx] le (num 384) (num 1024) by ipra_le 640)
      (le_congr (pw_numeral 4 5) (.eqRefl _) (pw_le_pw _ hx₄))
  have lim := le_congr (.eqRefl _) (pw_add x (num 5) (num 6)).eqSymm (Common.mul_le_mul c k₆)
  exact le_trans lim (le_trans (pw_le_pw_exp hx (by ipra_le 113)) hb)

theorem cubic_rank_room (s : Inputs) (x t B p T : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s x t B p
    Γ ⊢[PRAAx] le (num 384*T*z.rank) (arch T z.placeCount z.lifts z.base) := by
  intro z
  have cap := base_rank_room s x t B p srcF srcG large hB
  have hf := placeCount_positive s x t B p srcF.andE₁
  have hm : Γ ⊢[PRAAx] le one z.lifts := pw_one_le Common.one_le_two _
  have hj := strictBinaryLength_positive (Γ := Γ) z.base
  have pad := Common.mul_le_mul (Common.mul_le_mul hf hm) (Common.mul_le_mul hj hj)
  exact le_congr (by ipra_ring) (by unfold arch; ipra_ring)
    (mul_le_mul_left T (Common.mul_le_mul pad cap))

theorem cubic_margin_cofinal (s : Inputs) (x t B p T : PTm 1)
    (right : s.rightModulus = one)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x)
    (hB : Γ ⊢[PRAAx] le (num 72) B) (hT : Γ ⊢[PRAAx] le one T) :
    let z := data s x t B p
    let R := auxiliaryRank x
    let D := denominator s x t B
    let ℓ := TerminalAmountReserve.level s x t B
    let β := budget D T z.lifts z.rank ℓ
    let γ := upper (T*z.placeCount*x*z.base) z.baseLogNum z.baseLogDen B z.lifts z.rank
    let W := arch T z.placeCount z.lifts z.base
    Γ ⊢[PRAAx] le (num 32*(R+num 4*z.rank)*γ) (num 32*(R+num 4*z.rank)*β+num 9*W) := by
  intro z R D ℓ β γ W
  have hp := le_trans (Common.one_le_succ (num 71)) hB
  ipra_rcases cofinal_rank_bounds s x t B p srcF srcG large hp as ⟨hk,rank,sq⟩
  have hm : Γ ⊢[PRAAx] le one z.lifts := pw_one_le Common.one_le_two _
  have hD := (exact_scale s x t B srcF srcG large hp).andE₁
  have far := far_cutoff_guards s x t srcF srcG large
  have logs := TerminalLogReserve.log_reserve B z.conductor z.far hp far.andE₂.andE₁ far.andE₁ far.andE₂.andE₂
  have hL := le_trans (Common.one_le_mul _ _ (Common.one_le_succ (num 99)) logs.andE₁) logs.andE₂
  have scale := TerminalRateVolumeScale.cofinal s x t B p right srcF srcG large hp hL
  refine cubic_margin D T z.placeCount z.lifts x z.base R z.rank z.baseLogNum z.baseLogDen B ℓ
    hB hD hT hm hk logs.andE₁ sq rank ?_ ?_ scale
  · have pad : Γ ⊢[PRAAx] le (num 384*T*z.rank) (arch T z.placeCount z.lifts z.base) :=
      cubic_rank_room s x t B p T srcF srcG large hp
    ipra_le sl pad + 384*𝔞 z.rank*sl hT
  · have cap : Γ ⊢[PRAAx] le (num 4*(B*z.baseLogNum+z.baseLogDen))
        (num 3*strictBinaryLength z.base*(B*z.baseLogDen)) :=
      log_digits_with_endpoint B z.baseLogDen z.base
        (le_trans (show Γ ⊢[PRAAx] le (num 24) (num 72) by ipra_le 48) hB)
    apply Common.mul_cancel_le (Common.one_le_succ (Γ := Γ) (num 3))
    ipra_le sl cap + 𝔞 (strictBinaryLength z.base*(B*z.baseLogDen))

#print axioms cofinal_rank_bounds
#print axioms rank_sixth
#print axioms base_rank_room
#print axioms cubic_rank_room
#print axioms cubic_margin_cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
