import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexTable
import IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows

/-! # The index allowance outside the small nonsplit primes

Only the level prime contributes. Its loss carries the full scale, so
the index quotient has no rounding error. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 9600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis.GammaEulerMesh (factorial_positive)
open TerminalGainPrice (at_variable)
open TerminalIndexTable (row)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalOriginalPrimeLoss (smallNonsplit)
open TerminalSourceGain (scale)
open LeanProofs.IPRA.Analysis.Products (fact)
open private small_bit from
  IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Products.TerminalPrimeLossAllRows

variable {Γ : List (Fm PTm 1)}

def levelTerm (z : SourceData) (p : PTm 1) :=
  eqb p z.exceptionPrime*(two*z.lifts*z.placeCount*z.base)

theorem inactive_index (z : SourceData) (p P C : PTm 1)
    (hz : Γ ⊢[PRAAx] le one z.baseLogDen)
    (off : Γ ⊢[PRAAx] smallNonsplit z.twist p z.far ≐ zero) :
    Γ ⊢[PRAAx] inst2 z.signed.neg p (var 0) ≐ scale z * levelTerm z p ⋏
      row z P (C*one) p (var 0) ≐ P*(num 9*C*levelTerm z p) := by
  have loss : Γ ⊢[PRAAx] inst2 z.signed.neg p (var 0) ≐ scale z * levelTerm z p := by
    simp only [z.loss_at, at_variable, TerminalOriginalPrimeLoss.numerator]
    ipra_rw [off, monus_zero]
    unfold TerminalOriginalPrimeLoss.level scale levelTerm
    ipra_ring
  have pos : Γ ⊢[PRAAx] le one (scale z) :=
    Common.one_le_mul _ _ (Common.one_le_two_mul _ (factorial_positive z.far))
      (Common.one_le_mul _ _ hz hz)
  refine .andI loss ?_
  simp only [row, at_variable]
  apply Division.quo_eq_mul (Common.pos_of_one_le pos)
  ipra_lc 𝔞 (num 9*P*C) * natEq loss

/-- The floor in the index costs at most one unit, and only on the
small nonsplit support. At the level prime the quotient is exact. -/
theorem index_lower (z : SourceData) (p P C : PTm 1)
    (hz : Γ ⊢[PRAAx] le one z.baseLogDen)
    (power : Γ ⊢[PRAAx] P ≐ z.rank*fact z.far) :
    let H := z.baseLogDen*z.baseLogDen
    let b := inst2 z.signed.neg p (var 0)
    let i := row z P (C*one) p (var 0)
    Γ ⊢[PRAAx] le (num 9*z.rank*C*b) (two*H*(i+smallNonsplit z.twist p z.far)) := by
  intro H b i
  let F := fact z.far
  have hf := factorial_positive (Γ := Γ) z.far
  ipra_rcases small_bit z.twist p z.far as off | on with [hz,power,hf]
  · have h := inactive_index z p P C hz off
    have loss := h.andE₁
    unfold scale TerminalOriginalPrimeLoss.denominator at loss
    refine le_congr (.eqRefl _) (congrMul (.eqRefl _) (congrAdd h.andE₂.eqSymm off.eqSymm)) ?_
    apply Order.le_of_eq
    dsimp only [b,H]
    ipra_rw [loss,power]
    ipra_ring
  have hd := Common.one_le_mul _ _ (Common.one_le_two_mul _ hf) (Common.one_le_mul _ _ hz hz)
  have t := le_of_lt (Division.lt_mul_succ_quo (x := num 9*P*(C*one)*b) (Common.pos_of_one_le hd))
  dsimp only [i,row]
  rw [at_variable,at_variable,at_variable]
  apply Common.mul_cancel_le hf
  ipra_le [scale,TerminalOriginalPrimeLoss.denominator,H,b,F] sl t
    with 𝔞 (num 9*C*b)*natEq power + 𝔞 (two*F*H)*natEq on

#print axioms inactive_index
#print axioms index_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
