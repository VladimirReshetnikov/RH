import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLiftBranchPrice

/-! # Charging the projection on the trimmed diagram

The denominator estimate uses only the boxes remaining after trimming.
Raise the base to the positive budget before raising the exponent.
This also covers the empty diagram. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost

open_ipra
open FinalLevelPlaceCount (fullCount full_count_eq)
open PrimeRemainderAdmissibleRanks (nearRank auxiliaryRank)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPrincipalLevel (cutoffWithPrincipal)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open TerminalGainCofinalSource (data)

variable {Γ : List (Fm PTm 1)} (s : Inputs) (x t B : PTm 1) {T a : PTm 1}

theorem trim_expense (srcF : Γ ⊢[PRAAx] source s.leftModulus s.twist)
    (srcG : Γ ⊢[PRAAx] source s.rightModulus s.twist)
    (six : Γ ⊢[PRAAx] dvd (num 6) s.leftModulus)
    (large : Γ ⊢[PRAAx] le (cutoffWithPrincipal s t) x)
    (hB : Γ ⊢[PRAAx] le one B)
    (ht : Γ ⊢[PRAAx] le T (tallBoxes (data s x t one zero).rank (nearRank x)
      (auxiliaryRank x) (fullCount s.leftModulus x)))
    (ha : Γ ⊢[PRAAx] le a (pw (pw T T) (num 3))) :
    Γ ⊢[PRAAx] le (a*a) (expense s x t B) := by
  have h := cofinal s x t B zero srcF srcG six large hB
  unfold tallBoxes at ht
  ipra_rw [full_count_eq s.leftModulus x srcF.andE₁ six] at ht
  have budget : Γ ⊢[PRAAx] le T (limit s x t B zero) := le_trans ht h.andE₁
  have power := le_trans (pw_le_pw T budget) (pw_le_pw_exp h.andE₂.andE₁ budget)
  have cube := le_trans ha (pw_le_pw (num 3) power)
  exact le_congr (.eqRefl _) (Common.pw_two _).eqSymm (Common.mul_le_mul cube cube)

#print axioms trim_expense

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftBranchCost
