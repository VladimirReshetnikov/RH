import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateHeckeBudget

/-! # Room for the dyadic root and harmonic rounding errors

One archimedean allowance pays for three units per paired rank
and eight further units, all at the common denominator T. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget

open_ipra
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open QuarticTaylorBudgets (strictBinaryLength_positive)
open TerminalGainCofinalSource (data geometry placeCount_positive)

variable {Γ : List (Fm PTm 1)}

theorem root_room (s : Inputs) (x t B p T : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Γ ⊢[PRAAx] le one B) :
    let z := data s x t B p
    Γ ⊢[PRAAx] le (T*(num 8+num 3*(two*quo z.rank two))) (arch T z.placeCount z.lifts z.base) := by
  intro z
  ipra_rcases geometry s x t B p srcF srcG large hB as ⟨hx₄,hr,_,hk,hb,_⟩
  have hx := le_trans (Common.one_le_succ (num 3)) hx₄
  have half : Γ ⊢[PRAAx] le (two*quo z.rank two) z.rank := Division.mul_quo_le (.eqRefl two)
  have fee : Γ ⊢[PRAAx] le (num 8+num 3*(two*quo z.rank two)) (num 20*pw x (num 5)) := by
    ipra_le 3*sl half + 3*sl hk + 3*sl hr + 11*sl (pw_one_le hx (num 5))
  have cube : Γ ⊢[PRAAx] le (num 20) (pw x (num 3)) :=
    le_trans (show Γ ⊢[PRAAx] le (num 20) (num 64) by ipra_le 44)
      (le_congr (pw_numeral 4 3) (.eqRefl _) (pw_le_pw _ hx₄))
  have fit := le_trans fee (le_congr (.eqRefl _) (pw_add x (num 3) (num 5)).eqSymm
    (mul_le_mul_right (pw x (num 5)) cube))
  have cap : Γ ⊢[PRAAx] le (num 8+num 3*(two*quo z.rank two)) z.base :=
    le_trans fit (le_trans (pw_le_pw_exp hx (by ipra_le 116)) hb)
  have hf : Γ ⊢[PRAAx] le one z.placeCount := placeCount_positive s x t B p srcF.andE₁
  have hm : Γ ⊢[PRAAx] le one z.lifts := pw_one_le Common.one_le_two _
  have hj := strictBinaryLength_positive (Γ := Γ) z.base
  have pad := Common.mul_le_mul (Common.mul_le_mul hf hm) (Common.mul_le_mul hj hj)
  exact le_congr (by ipra_ring) (by unfold arch; ipra_ring)
    (mul_le_mul_left T (Common.mul_le_mul pad cap))

#print axioms root_room

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateHeckeBudget
