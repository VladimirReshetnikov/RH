import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantCombined
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalPrincipalSupport

/-! # The valuation test away from the ordinary loss

Both gain rows vanish. At the level the remaining loss can still
offset a negative valuation or a negative combined charge. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open GradedExponential (stack_fee_of_zero_rows)
open Products (fact)
open Primes (prime)
open RationalPrimeValuation (value)
open TerminalGainPrice (at_variable)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeLoss (smallNonsplit)
open TerminalStandardTail (valid)

variable {Γ : List (Fm PTm 1)} (z : SourceData) (h r : PTm 1)

def stackLevelCredit (p : PTm 1) :=
  eqb p z.exceptionPrime*(num 4*h*r*z.lifts*z.placeCount*z.base)

theorem level_allowance_at :
    Γ ⊢[PRAAx] stackLevelCredit z h r z.exceptionPrime ≐ num 4*h*r*z.lifts*z.placeCount*z.base :=
  mul_eq_of_left_one (eqb_of_eq (.eqRefl _))

theorem level_allowance_off (p : PTm 1) (other : Γ ⊢[PRAAx] neg (p ≐ z.exceptionPrime)) :
    Γ ⊢[PRAAx] stackLevelCredit z h r p ≐ zero :=
  mul_eq_zero_of_left (eqb_of_ne other)

theorem inactive_loss (p : PTm 1)
    (off : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ zero) :
    Γ ⊢[PRAAx] h*r*inst2 z.signed.neg p (var 0) ≐
      (z.baseLogDen*z.baseLogDen)*fact z.far*stackLevelCredit z h r p := by
  simp only [z.loss_at,at_variable,TerminalOriginalPrimeLoss.numerator]
  ipra_rw [off,monus_zero]
  unfold TerminalOriginalPrimeLoss.level TerminalOriginalPrimeLoss.denominator stackLevelCredit
  ipra_ring

theorem inactive_stack_fee (C : ZB) (Q p : PTm 1)
    (ok : Γ ⊢[PRAAx] valid z (var 0)) (hp : Γ ⊢[PRAAx] prime p)
    (off : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ zero)
    (paid : Γ ⊢[PRAAx] zle (-value p Q) (C.val p (var 0) + ZT.ofNat (stackLevelCredit z h r p))) :
    Γ ⊢[PRAAx] zle (stackFee (z.baseLogDen*z.baseLogDen) (fact z.far) h r z.lifts
      (inst2 (principal z) p (var 0)) (inst2 z.signed.neg p (var 0))
      (ZT.ofNat zero) (ZT.ofNat zero) (ZT.ofNat zero) (value p Q))
      ((combinedRow z h r C).val p (var 0)) := by
  have alt := small_or_zero z p (var 0) ok hp
  simp only [at_variable] at alt
  have empty : Γ ⊢[PRAAx] inst2 (principal z) p (var 0) ≐ zero ⋏
      inst2 (units z) p (var 0) ≐ zero := by
    ipra_cases alt as [hit,both] with [off]
    · exact succ_ne_zero' _ (a := zero) (hit.eqSymm.eqTrans off)
    · exact both
  refine IntOrder.zle_congr rfl (ZT.toZ_eq (combined_row_at (Γ := Γ) z h r C p)).symm
    (stack_fee_of_zero_rows (M := z.rank) (L := z.lifts) (h := h) (r := r)
      empty.andE₁ empty.andE₂ ?_)
  ipra_zle 𝔞 (z.baseLogDen*z.baseLogDen*fact z.far)*zsl paid with natEq (inactive_loss z h r p off)

#print axioms level_allowance_at
#print axioms level_allowance_off
#print axioms inactive_loss
#print axioms inactive_stack_fee

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
