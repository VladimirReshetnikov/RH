import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.RationalNonnegativePowerOrder
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SelectedLevelFinalPrime
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSchedule

/-! The exceptional prime computed from the integral discriminant and
the lower observation of 2π meets both endpoints of the rate schedule.
The lower estimate uses the powered target before rounding. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateSelected

open_ipra
open LeanProofs.IPRA.Analysis.RationalNonnegativePowerOrder (natural_power_order_reflect)
open LeanProofs.IPRA.AnalyticNumberTheory.Riemann.PacketLanguage (primeCode)
open FinalLevelCofinalPower (cofinal_width_reserve piPrecision)
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower scaledExponent)
open PrimeRemainderAdmissibleConductor (conductor)
open PrimeRemainderAdmissibleMultiple (baseExponent cutoffExponent weight_base_window)
open PrimeRemainderAdmissibleRanks (nearRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel
  (cofinalBase cofinal_cutoff_bounds cutoffWithPrincipal farCutoff windowWidth)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrincipalLevelComputedNorm (normData)
open PrincipalLevelModulus (progressionModulus)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open PrimeWindowTowerFinalSupply (principal_norm_above_cutoff)
open SelectedLevelFinalPrime (integral_power_bounds integral_supply sixteen_of_orig)
open TerminalGainArchCofinal (chosen_window level levelAvailable)
open TerminalGainCofinalSource (data)
open TerminalRateSchedule (window)

variable {Γ : List (Fm PTm 1)}

def limit (s : Inputs) (x : PTm 1) :=
  pw (conductor s.leftModulus x*s.twist) (levelPower (fullCount s.leftModulus x))

theorem far_le_base (s : Inputs) (x t : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] le (farCutoff s x t) (cofinalBase s x t) := by
  let N := farCutoff s x t
  have bounds := (cofinal_cutoff_bounds s x t srcF srcG large).andE₂
  have hw := weight_base_window _ N bounds.andE₁
    (le_trans bounds.andE₁ bounds.andE₂.andE₁) bounds.andE₂.andE₁
  have e : Γ ⊢[PRAAx] le (cutoffExponent N) (baseExponent N) := by
    exact le_trans (le_base_pw (Common.one_le_succ (num 5)))
      (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (Common.one_le_succ (num 3))))
  exact le_trans (le_of_lt (lt_blog_all N))
    (le_trans (pw_le_pw_exp Common.one_le_two e) hw.andE₂.andE₁)

def certified (s : Inputs) (x t B D : PTm 1) :=
  normData s.twist (progressionModulus s.leftModulus s.twist x)
    (cofinalBase s x t) (windowWidth s x t) ⋏
  levelAvailable s x t D ⋏ le one (ap1 primeCode (level s x t D)) ⋏
  window (data s x t B (level s x t D))

/-- Keep the lower bound before weakening it to the far cutoff.
The scalar action needs this power bound for its period. -/
theorem selected_power (s : Inputs) (x t B D : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (Dlo : Γ ⊢[PRAAx] le one D) (Dhi : Γ ⊢[PRAAx] le D (limit s x)) :
    Γ ⊢[PRAAx] certified s x t B D ⋏
      le (pw (cofinalBase s x t) (nearRank x)) (level s x t D) := by
  let k := piPrecision s x
  let P := FinalLevelPiBracket.numerator k
  let T := FinalLevelPiBracket.denominator k
  let p := level s x t D
  have principal : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x := le_trans (le_add_right _ _) large
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) principal
  have pair := principal_norm_above_cutoff s x t srcF srcG large (sixteen_of_orig _ orig) div
  have pi := FinalLevelPiBracket.size_bounds k (FinalLevelPiBracket.precision_positive (Γ := Γ)
    (scaledExponent (nearRank x) (fullCount s.leftModulus x)))
  have low : Γ ⊢[PRAAx] le T P := by ipra_le! with [pi.andE₂.andE₁]
  have high : Γ ⊢[PRAAx] le P (cofinalBase s x t*T) :=
    le_trans pi.andE₂.andE₂ (mul_le_mul_right _
      (le_trans (le_congr (pw_numeral 2 3) (.eqRefl _) (pw_le_pw_exp Common.one_le_two
        (by ipra_le! with [Common.pw_two (Γ := Γ) (windowWidth s x t + two)])))
        (cofinal_width_reserve s x t srcF srcG places)))
  have supply := integral_supply s x t D P T srcF srcG large orig div pi.andE₁ Dlo Dhi low high
  have h := chosen_window s x t D srcF srcG principal orig Dlo Dhi pair supply
  have upper := TerminalGainArchLevelUpper.cofinal s x t D p srcF srcG principal orig Dlo Dhi
    pair h.andE₂.andE₂.andE₂
  have powers := integral_power_bounds s x t D P T srcF srcG principal orig pi.andE₁ Dlo Dhi low high pair
  have lower := natural_power_order_reflect _ p _ powers.andE₂.andE₁
    (Common.mul_cancel_le powers.andE₁ (le_trans powers.andE₂.andE₂.andE₁ h.andE₂.andE₂.andE₁))
  have hm : Γ ⊢[PRAAx] le one (nearRank x) := pw_one_le Common.one_le_two _
  refine .andI ?_ lower
  exact .andI pair (.andI supply (.andI h.andE₁.andE₁ (.andI
    (le_trans (far_le_base s x t srcF srcG places) (le_trans (le_base_pw hm) lower)) upper)))

theorem selected (s : Inputs) (x t B D : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one)))
    (Dlo : Γ ⊢[PRAAx] le one D) (Dhi : Γ ⊢[PRAAx] le D (limit s x)) :
    Γ ⊢[PRAAx] certified s x t B D :=
  (selected_power s x t B D srcF srcG large orig div Dlo Dhi).andE₁

#print axioms selected_power
#print axioms selected

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateSelected
