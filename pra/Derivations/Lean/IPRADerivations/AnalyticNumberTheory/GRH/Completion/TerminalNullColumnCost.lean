import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullColumnRange
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleRanks

/-! Use the least L with d < p^L as the digit count for the factorial
loss. It is zero for the empty diagram. Thus the only dimension factor
is the cubic bound on the direction variables. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open private leastExponent least_exponent_found earlier_power_lt least_exponent_le from
  IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderAdmissibleRanks

variable {n : ℕ} {Γ : List (Fm PTm n)}

def slotDigits (p d : PTm n) := leastExponent p (succ d)

def slotCost (p Q N d : PTm n) := slotCount Q N * slotDigits p d

theorem slot_small (p d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] lt d (pw p (slotDigits p d)) :=
  (least_exponent_found p (succ d) hp.andE₁).andE₁

theorem slot_earlier (p d j : PTm n) (hj : Γ ⊢[PRAAx] lt j (slotDigits p d)) :
    Γ ⊢[PRAAx] le (pw p j) d :=
  (succ_monus_succ _ _).eqSymm.eqTrans (earlier_power_lt p (succ d) j hj)

theorem slot_cost_le (p Q N d j : PTm n) (hj : Γ ⊢[PRAAx] lt d (pw p j)) :
    Γ ⊢[PRAAx] le (slotCost p Q N d) (slotCount Q N*j) :=
  mul_le_mul_left _ (least_exponent_le p (succ d) j hj)

theorem slot_cost_zero (p Q N : PTm n) :
    Γ ⊢[PRAAx] slotCost p Q N zero ≐ zero := by
  have cover : Γ ⊢[PRAAx] lt zero (pw p zero) :=
    le_congr (.eqRefl _) (pw_zero p).eqSymm (le_refl one)
  exact le_antisymm (le_congr (.eqRefl _) (mul_zero _) (slot_cost_le p Q N zero zero cover)) (zero_le _)

#print axioms slot_small
#print axioms slot_earlier
#print axioms slot_cost_le
#print axioms slot_cost_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
