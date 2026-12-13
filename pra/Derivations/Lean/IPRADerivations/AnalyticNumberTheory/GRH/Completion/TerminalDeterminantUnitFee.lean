import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantUnitSum

/-! Insert the full unit correction at a clearing denominator divisible by the far factorial. Its contribution to the price can be evaluated before the residual row is chosen. -/

set_option autoImplicit false
set_option maxHeartbeats 910000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.SumTactics (inst2_mul inst2_zero)
open Products (fact)
open SignedGammaWindowSelection.Grid (scalarAt)
open TerminalOriginalGainTranspose (allUnits)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalGainPrice (at_variable)
open TerminalGainCopies (copies repeated)
open TerminalGainFold (weighted)

variable {Γ : List (Fm PTm 1)}

def clearing (z : SourceData) (A : PTm 1) := fact z.far*A

def correction (z : SourceData) (A r : PTm 1) (R : ZB) :=
  copies (ZB.ofNat (units z)) (A*r*z.lifts*z.rank) + R

private theorem natural_weight (f w : PTm 2) (N y : PTm 1) :
    ZT.toZ Γ ((weighted (ZB.ofNat f) w).sum N y) =
      Groth.ι (Q.mk Γ (ap2 (sumF (f*w)) N y)) := by
  rw [← ZB.toZ_sum_ofNat]
  apply ZB.toZ_sum_congr
  ipra_enter [_hi]
  apply ZT.derive
  simp only [weighted,ZB.ofNat,ZB.toZ_val,inst2_mul,inst2_zero,Q.mk_mul,Q.mk_zero,map_mul,map_zero]
  ring

theorem correction_sum (z : SourceData) (A r : PTm 1) (R : ZB) (w : PTm 2) (N : PTm 1)
    (hQ : Γ ⊢[PRAAx] le one z.conductor)
    (hx : Γ ⊢[PRAAx] le one z.near)
    (hN : Γ ⊢[PRAAx] le z.near z.far)
    (hb : Γ ⊢[PRAAx] le one z.base)
    (div : Γ ⊢[PRAAx] dvd (z.conductor*z.far) z.base)
    (inside : Γ ⊢[PRAAx] le z.far N) :
    let U := allUnits z w z.far (var 0)
    Γ ⊢[PRAAx] ZT.eq ((weighted (correction z A r R) w).sum N (var 0))
      (ZT.ofNat (A*r*z.lifts*z.rank*U)+(weighted R w).sum N (var 0)) := by
  intro U
  have unitCost := unit_sum (Γ := Γ) z w N (var 0)
  simp only [at_variable] at unitCost
  have eq := unitCost hQ hx hN hb div inside
  have add := TerminalCorrectedGain.aggregate (Γ := Γ) (ZB.ofNat (units z)) (-R)
    (A*r*z.lifts*z.rank) w N (var 0)
  rw [at_variable] at add
  apply ZT.derive
  change ZT.toZ Γ ((weighted (TerminalCorrectedGain.net (ZB.ofNat (units z)) (-R)
    (A*r*z.lifts*z.rank)) w).sum N (var 0)) = _
  rw [ZT.toZ_eq add,ZT.toZ_sub,ZT.toZ_mul,natural_weight,natEq eq]
  change _ - ZT.toZ Γ ((-weighted R w).sum N (var 0)) = _
  simp only [U,ZB.toZ_sum_neg,ZT.toZ_add,ZT.toZ_ofNat,Q.mk_mul,map_mul]
  ring

#print axioms correction_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
