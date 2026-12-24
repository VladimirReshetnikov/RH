import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.WeightedPowerSum
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalGainCofinalLogLevel
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGainScalarCofinalBudget

/-! The source shortness loss pays the projection charge, four
jet-size error units and twice the rounding base at the actual
cofinal cutoffs. All amounts use the weight-base logarithm denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchLoss

open_ipra
open LeanProofs.IPRA.Analysis.WeightedPowerSum (absorb)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces fixed_conductor fixed_scale_separation)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (base_log_lower data geometry placeCount_positive)
open TerminalOriginalPrimeExponent (SourceData)

def projection (z : SourceData) := pw z.near (num 99)*pw z.baseLogDen (num 4)
def jetError (z : SourceData) := z.placeCount*(z.near*z.base)*(pw z.baseLogNum (num 3)*z.baseLogDen)
def roundingBase (z : SourceData) := z.base*pw z.baseLogDen (num 4)
def allowance (z : SourceData) := z.placeCount*(z.near*z.base)*pw z.baseLogNum (num 4)

variable {Δ : List (Fm PTm 1)}

/-- Even after doubling the sum of the actual source allowances,
the fourth power of the weight-base logarithm pays the expense. -/
theorem cofinal (s : Inputs) (x t B P : PTm 1)
    (srcF : Δ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Δ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Δ ⊢[PRAAx] le (cutoffWithPlaces s t) x) (hB : Δ ⊢[PRAAx] le one B) :
    let z := data s x t B P
    Δ ⊢[PRAAx] le (two*(projection z+num 4*jetError z+two*roundingBase z)) (allowance z) := by
  intro z
  ipra_rcases geometry s x t B P srcF srcG large hB as ⟨hx₄,_,_,_,big,_,_,_⟩
  have hx := le_trans (Common.one_le_succ (num 3)) hx₄
  have near := (fixed_scale_separation s x t B srcF srcG large hB).andE₂.andE₁
  have xN : Δ ⊢[PRAAx] le x z.far :=
    le_trans (le_base_pw (Common.one_le_succ (num 999999))) near
  have hN : Δ ⊢[PRAAx] le two z.far := le_trans (by ipra_le!) (le_trans hx₄ xN)
  have hq := (fixed_conductor s x t srcF srcG large).andE₁
  have log : Δ ⊢[PRAAx] le (num 16*z.baseLogDen) z.baseLogNum :=
    (base_log_lower B z.conductor z.far hB hq hN).andE₂
  have cover : Δ ⊢[PRAAx] le (pw x (num 99)) z.base :=
    le_trans (pw_le_pw_exp hx (by ipra_le!)) big
  have mass := Common.one_le_mul _ _ (placeCount_positive s x t B P srcF.andE₁) hx
  have small : Δ ⊢[PRAAx] le (pw x (num 99)+two*z.base) (num 3*(z.placeCount*(x*z.base))) := by
    ipra_le sl cover + 3*𝔞 z.base*sl mass
  have paid := absorb _ _ (num 3) (num 4) two (num 3) z.baseLogNum z.baseLogDen small
    (le_trans (by ipra_le!) log) (le_trans (by ipra_le!) log)
  change Δ ⊢[PRAAx] le (two*(pw x (num 99)*pw z.baseLogDen (succ (num 3))+
    num 4*(z.placeCount*(x*z.base)*(pw z.baseLogNum (num 3)*z.baseLogDen))+
    two*(z.base*pw z.baseLogDen (succ (num 3))))) _
  exact le_congr (by ipra_ring) (.eqRefl _) paid

#print axioms cofinal

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalGainArchLoss
