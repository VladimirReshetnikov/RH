import IPRADerivations.Foundations.CeilingDivision

/-! # Paying for the center error per box of a lift

At precision r the center can change by one part in r per box.
Use thirty-two such parts for local errors. Rounding the unit
up at the factorial denominator costs at most another factor of
two. Even at the largest permitted number of boxes this takes
four of the logarithmic units in the source allowance. -/

set_option autoImplicit false
set_option maxHeartbeats 690000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit

open_ipra
open LeanProofs.IPRA.Foundations.CeilingDivision (ceilDiv ceilDiv_mul ceilDiv_lt_add)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def boxRate (r E F : PTm n) := num 32*E*ceilDiv F r

theorem box_allowance (r E F S f a A : PTm n)
    (hr : Γ ⊢[PRAAx] le one r) (hf : Γ ⊢[PRAAx] le r F)
    (count : Γ ⊢[PRAAx] le S (r*f*a))
    (logs : Γ ⊢[PRAAx] le (num 16*F) A) :
    Γ ⊢[PRAAx] le (num 32*E*F) (r*boxRate r E F) ⋏
      le (S*boxRate r E F) (num 4*E*f*a*A) := by
  have hi := le_of_lt (ceilDiv_lt_add F r hr)
  unfold boxRate
  refine .andI ?_ ?_
  · ipra_le 32*𝔞 E*sl (ceilDiv_mul F r hr)
  · ipra_le 32*𝔞 (E*ceilDiv F r)*sl count + 32*𝔞 (E*f*a)*(sl hi + sl hf) +
      4*𝔞 (E*f*a)*sl logs

#print axioms box_allowance

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLiftCredit
