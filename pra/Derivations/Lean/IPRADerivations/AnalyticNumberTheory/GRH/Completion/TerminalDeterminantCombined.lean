import IPRADerivations.Analysis.Exponential.FiniteSeries.Graded.ThresholdCombined
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalDeterminantThreshold
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardTail

/-! # The same signed correction for the local stacks and the weighted sum

Subtract the unit contribution from the combined charge after clearing
at the far factorial and the squared logarithm denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SignedWeightedNatural (signed_nat_val natural_weight)
open GradedExponential (halfThreshold stack_fee_of_combined)
open Products (fact)
open TerminalCorrectedGain (net net_at aggregate)
open TerminalGainCopies (copies copies_at repeated)
open TerminalGainFold (weighted)
open TerminalGainPrice (at_variable)
open TerminalOriginalGainTranspose (allUnits)
open TerminalOriginalPrimeExponent (SourceData)
open TerminalStandardTail (valid)

variable {Γ : List (Fm PTm 1)} (z : SourceData) (h r : PTm 1) (C : ZB)

def combinedRow :=
  net C (copies (ZB.ofNat (units z)) (valuationClearing z h*r*z.lifts*z.rank))
    ((z.baseLogDen*z.baseLogDen)*fact z.far)

theorem combined_row_at (p : PTm 1) :
    Γ ⊢[PRAAx] ZT.eq ((combinedRow z h r C).val p (var 0))
      (ZT.ofNat ((z.baseLogDen*z.baseLogDen)*fact z.far)*C.val p (var 0) -
        ZT.ofNat (valuationClearing z h*r*z.lifts*z.rank*inst2 (units z) p (var 0))) := by
  unfold combinedRow
  apply ZT.derive
  rw [ZT.toZ_eq (net_at C _ _ p (var 0)),ZT.toZ_sub,copies_at,signed_nat_val]
  simp only [at_variable,ZT.toZ_sub,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul]

theorem combined_row_sum (w : PTm 2) (N : PTm 1)
    (ok : Γ ⊢[PRAAx] valid z (var 0)) (inside : Γ ⊢[PRAAx] le z.far N) :
    Γ ⊢[PRAAx] ZT.eq ((weighted (combinedRow z h r C) w).sum N (var 0) +
      ZT.ofNat (valuationClearing z h*r*z.lifts*z.rank*allUnits z w z.far (var 0)))
      (ZT.ofNat ((z.baseLogDen*z.baseLogDen)*fact z.far)*(weighted C w).sum N (var 0)) := by
  have cost := unit_sum (Γ := Γ) z w N (var 0)
  simp only [valid,at_variable] at ok
  simp only [at_variable] at cost
  ipra_rcases ok as ⟨hQ,hx,hN,hb,div,_⟩
  have total := cost hQ hx hN hb div inside
  unfold combinedRow
  apply ZT.derive
  rw [ZT.toZ_add,ZT.toZ_eq (aggregate C _ _ w N (var 0)),ZT.toZ_sub,
    ZT.toZ_eq (repeated (ZB.ofNat (units z)) w _ N (var 0))]
  simp only [at_variable,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,map_mul,natural_weight,natEq total]
  ring

theorem combined_stack_fee (p : PTm 1) (e t g : ZT 1)
    (hL : Γ ⊢[PRAAx] le one z.lifts) (hZ : Γ ⊢[PRAAx] le one z.baseLogDen)
    (cost : Γ ⊢[PRAAx] zle (ZT.ofNat two*(e+t)-g) (C.val p (var 0))) :
    Γ ⊢[PRAAx] zle (stackFee (z.baseLogDen*z.baseLogDen) (fact z.far) h r z.lifts
      (inst2 (principal z) p (var 0)) (inst2 z.signed.neg p (var 0)) (stackThreshold z p) e t g)
      ((combinedRow z h r C).val p (var 0)) := by
  have gain := Order.le_of_eq (single_gain_split (Γ := Γ) z p).eqSymm
  have lower : Γ ⊢[PRAAx] zle (ZT.ofNat z.lifts*halfThreshold z.lifts
      (z.baseLogDen*z.baseLogDen) (fact z.far) (z.singleGain p)
      (inst2 z.signed.neg p (var 0))) (stackThreshold z p) := IntOrder.zle_refl _
  exact IntOrder.zle_congr rfl (ZT.toZ_eq (combined_row_at (Γ := Γ) z h r C p)).symm
    (stack_fee_of_combined (h := h) (r := r) hL (Common.one_le_mul _ _ hZ hZ)
      (GammaEulerMesh.factorial_positive z.far) lower gain cost)

#print axioms combined_row_at
#print axioms combined_row_sum
#print axioms combined_stack_fee

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalDeterminantProduct
