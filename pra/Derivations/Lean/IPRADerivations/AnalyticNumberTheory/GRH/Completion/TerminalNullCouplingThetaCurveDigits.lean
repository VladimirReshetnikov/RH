import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnCost
import IPRADerivations.AnalyticNumberTheory.ArithmeticFunctions.Factorization.Valuation

/-! For positive degree d, the digit count used for the factorial loss
is also a positive cutoff for the terms in the curve equations. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def curveLast (p d : PTm n) := pred (slotDigits p d)

theorem curve_digits (p d : PTm n) (hp : Γ ⊢[PRAAx] prime p) (hd : Γ ⊢[PRAAx] le one d) :
    let T := succ (curveLast p d)
    Γ ⊢[PRAAx] (T ≐ slotDigits p d) ⋏ le T d ⋏ lt d (pw p T) := by
  intro T
  have cover := slot_small p d hp
  have pos : Γ ⊢[PRAAx] le one (slotDigits p d) := by
    ipra_cases (lt_or_eq_of_le (zero_le (slotDigits p d))) as [hlt,hz] with [cover,hd]
    · exact hlt
    ipra_rw [hz.eqSymm,pw_zero] at cover
    exact le_lt_absurd _ hd cover
  have eq : Γ ⊢[PRAAx] T ≐ slotDigits p d := (Common.pos_of_one_le pos).eqSymm
  have earlier := slot_earlier p d (curveLast p d) (le_congr (.eqRefl _) eq (le_refl T))
  refine .andI eq (.andI (le_trans (Valuation.lt_pw hp.andE₁ _) earlier) ?_)
  ipra_rw [eq]
  exact cover

#print axioms curve_digits

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
