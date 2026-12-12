import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Convolution.ConvolutionAssoc
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.ActualScheduleWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateSelected

/-! A total level selector for the ordinary rate program. The input
may be the actual absolute discriminant. The normalization preserves
every positive input within the conductor bound. It supplies the
arithmetic window even before a field is identified. -/

set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 4500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateLevel

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.ConvolutionAssoc (rem_small)
open ActualScheduleWindow (succ_pred)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open PrimeRemainderCofinalPrincipalLevel (cofinal_cutoff_bounds)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open PrimeWindowSupplyCofinal (cutoffWithSupply)
open PrimeWindowTowerFinalSubstitution (supplyThreshold)
open TerminalRateSelected (limit certified selected)

variable {Γ : List (Fm PTm 1)}

def normalize (s : Inputs) (x D : PTm 1) :=
  succ (rem (pred D) (limit s x))

theorem unchanged (s : Inputs) (x D : PTm 1)
    (lo : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] le D (limit s x)) :
    Γ ⊢[PRAAx] normalize s x D ≐ D := by
  have below : Γ ⊢[PRAAx] lt (pred D) (limit s x) :=
    le_congr (succ_pred lo).eqSymm (.eqRefl _) hi
  exact (congrSucc (rem_small below)).eqTrans (succ_pred lo)

theorem bounds (s : Inputs) (x t D : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x) :
    Γ ⊢[PRAAx] le one (normalize s x D) ⋏ le (normalize s x D) (limit s x) := by
  have hq := (cofinal_cutoff_bounds s x t srcF srcG large).andE₂.andE₁
  have hd := le_trans Common.one_le_two srcF.andE₂.andE₁.andE₁
  have positive : Γ ⊢[PRAAx] le one (limit s x) := pw_one_le (Common.one_le_mul _ _ hq hd) _
  exact .andI (Common.one_le_succ _) (rem_lt (pred D) _ positive)

theorem choose (s : Inputs) (x t B D : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (large : Γ ⊢[PRAAx] le (cutoffWithSupply supplyThreshold s t) x)
    (orig : Γ ⊢[PRAAx] dvd (num 18480) s.leftModulus)
    (div : Γ ⊢[PRAAx] dvd s.leftModulus (two*(s.twist+one))) :
    Γ ⊢[PRAAx] certified s x t B (normalize s x D) := by
  have h := bounds s x t D srcF srcG
    (le_trans (le_add_right _ _) (le_trans (le_add_right _ _) large))
  exact selected s x t B _ srcF srcG large orig div h.andE₁ h.andE₂

#print axioms unchanged
#print axioms choose

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateLevel
