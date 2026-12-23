import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Totient.PhiUpper
import IPRADerivations.Core.InductTactics
import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.OrderTactics

/-! # Elementary bounds on the totient

At an even modulus the multiples of two account for half of
all residues and are excluded. Above two the quadratic lower bound rules out
both zero and one as values of the totient. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.Totient

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)} {D : PTm n}

theorem phi_add_phi_le (hD : Γ ⊢[PRAAx] le two D) (even : Γ ⊢[PRAAx] dvd two D) :
    Γ ⊢[PRAAx] le (phi D + phi D) D := by
  ipra_cases (lt_or_le two D) as [large,small] with [hD,even]
  · have least := le_antisymm (PhiUpper.lpf_min (Euler.N_pos hD) (le_refl two) even)
      (Valuation.two_le_lpf D)
    have bound := le_congr (congrAdd (.eqRefl (phi D)) (congrAp2 quoF (.eqRefl D) least))
      (.eqRefl D) (PhiUpper.phi_add_quo hD (le_refl two) large even)
    ipra_le! with [bound,factor_of_dvd even]
  · ipra_le! with [TotientCorollaries.phi_lt hD,small]

theorem two_le_phi (hD : Γ ⊢[PRAAx] le (succ two) D) :
    Γ ⊢[PRAAx] le two (phi D) := by
  have bound := PhiLower.phi_lower_at (Γ := Γ) D
  ipra_cases (lt_or_le one (phi D)) as [large,small] with [hD,bound]
  · exact large
  · refine not_succ_le_self two _ ?_
    ipra_le! with [hD,bound,Common.mul_le_mul small small]

#print axioms phi_add_phi_le
#print axioms two_le_phi

end LeanProofs.IPRA.AnalyticNumberTheory.Totient
