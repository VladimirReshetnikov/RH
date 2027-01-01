import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchNormalization
import IPRADerivations.Foundations.EvenDifference

/-! # Halving the allowance in the branching scalar

The binary tower already covers the cofinal scale, so its degree is
even. This factor survives in the full place count and in the allowance.
Hence the level power left after dividing by the branching divisor
is an exact square. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 30000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open LeanProofs.IPRA.Foundations.EvenDifference (pow_half_square)
open FinalLevelPlaceCount (full_count_eq)
open PrimeRemainderAdmissibleRanks (fieldExponent)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalNearScale (cofinal_guards cutoffFloor)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces field_fit totalPlaceCount)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainArchCofinal (level)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t : PTm 1)

theorem place_count_even (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) :
    Γ ⊢[PRAAx] dvd two (totalPlaceCount x) := by
  have places : Γ ⊢[PRAAx] le (cutoffWithPlaces s t) x := le_trans (le_add_right _ _) large
  have floor : Γ ⊢[PRAAx] le (cutoffFloor s t) x := le_trans (le_add_right _ _) places
  ipra_rcases cofinal_guards s x t floor as ⟨_,_,_,_,_,ha,_⟩
  have fit := (field_fit s x t floor).andE₂.andE₂.andE₁
  have size : Γ ⊢[PRAAx] le two (pw two (fieldExponent x)) := le_trans (by ipra_le!) (le_trans ha fit)
  have pos := le_of_pw_two_le (le_congr (pw_one two).eqSymm (.eqRefl _) size)
  exact dvd_congr (mul_comm _ _) (dvd_mul_all _ (Common.dvd_pw two pos))

theorem allowance_even (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) :
    Γ ⊢[PRAAx] allowance s x t ≐ two * quo (allowance s x t) two := by
  have full := full_count_eq s.leftModulus x srcF.andE₁ six
  have even := dvd_congr full.eqSymm (dvd_mul_all _ (place_count_even s x t large))
  exact factor_of_dvd (dvd_mul_all _ (dvd_mul_all _ even))

theorem level_power_degree_even (I : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) :
    let N := level s x t I
    Γ ⊢[PRAAx] pw N (degree s x t) ≐ divisor s x t I * pw N (two * quo (allowance s x t) two) :=
  (level_power_degree s x t I srcF srcG large).eqTrans (congrMul (.eqRefl _)
    (congrAp2 powF (allowance_even s x t srcF six large) (.eqRefl _)))

theorem level_power_degree_square (I : PTm 1)
    (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x) :
    let N := level s x t I
    let q := quo (allowance s x t) two
    Γ ⊢[PRAAx] pw N (degree s x t) ≐ divisor s x t I * (pw N q * pw N q) :=
  (level_power_degree s x t I srcF srcG large).eqTrans (congrMul (.eqRefl _)
    (pow_half_square _ (allowance_even s x t srcF six large)).eqSymm)

#print axioms place_count_even
#print axioms allowance_even
#print axioms level_power_degree_even
#print axioms level_power_degree_square

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
