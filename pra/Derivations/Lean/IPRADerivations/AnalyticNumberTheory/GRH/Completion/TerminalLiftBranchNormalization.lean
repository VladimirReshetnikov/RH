import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchPrice

/-! # Exact exponent of the branching scalar

At the cofinal parameters the degree covers the entire allowance.
Consequently the squared denominator in the output price recovers
the full level power on multiplication by the allowance power. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchCofinal (level)
open TerminalGainCofinalSource (data geometry)
open TerminalLiftLevel (scale_bounds)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

theorem allowance_le_degree (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) :
    Γ ⊢[PRAAx] le (allowance s x t) (degree s x t) := by
  ipra_rcases geometry s x t one zero srcF srcG (le_trans (le_add_right _ _) large) (le_refl _) as
    ⟨h₄,hr,hm,_,hb,_⟩
  ipra_rcases scale_bounds s x t srcF large as ⟨hx,_,hf⟩
  have hx₁ : Γ ⊢[PRAAx] le one x := le_trans (by ipra_le!) h₄
  have mx := Common.le_of_sq_le (le_trans hm (mul_le_mul_right x h₄))
  have gap := gap_bound hx hr
  have cost : Γ ⊢[PRAAx] le (allowance s x t) (pw x (num 54)) :=
    le_congr (.eqRefl _) (by ipra_pow_eq) (Common.mul_le_mul (Common.mul_le_mul hf mx)
      (le_trans (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ Common.one_le_two)) gap))
  have count : Γ ⊢[PRAAx] le one (totalPlaceCount x) := by
    ipra_pos using [totalPlaceCount,BehrendOriginalPlaces.coefficient,BehrendOriginalPlaces.l0]
  have small := le_trans cost (le_trans (pw_le_pw_exp hx₁ (by ipra_le!)) hb)
  exact le_congr (by ipra_ring) (.eqRefl _)
    (Common.mul_le_mul (Common.mul_le_mul hx₁ small) count)

theorem level_power_degree (I : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) :
    let N := level s x t I
    Γ ⊢[PRAAx] pw N (degree s x t) ≐ divisor s x t I * pw N (allowance s x t) := by
  intro N
  have split := eq_add_of_le (allowance_le_degree s x t srcF srcG large)
  exact (congrAp2 powF (split.eqTrans (add_comm _ _)) (.eqRefl N)).eqTrans (pw_add _ _ _)

#print axioms allowance_le_degree
#print axioms level_power_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
