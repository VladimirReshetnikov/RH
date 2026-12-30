import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCyclicSavings

/-! # The reciprocal frame estimate at equal rank and dimension

The auxiliary exponent vanishes. Both the level saving and the
entire cyclic saving remain in the comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 65500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair

open_ipra

open LeanProofs.IPRA.Analysis
open FinalLevelPlaceCount (fullCount)
open FinalLevelTargetPower (levelPower)
open GammaEulerMesh (factorial_positive)
open NearRowsCofinal (cutoffCoordinate)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open Products (fact)
open RationalLogarithmRate (inverse_columns paid under under_congr)

variable {Γ : List (Fm PTm 1)} (w : NormPair) (q : Request)

theorem divided_inverse (r e M : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let E := levelPower (fullCount q.movingInputs.leftModulus cutoffCoordinate)
    let F := fact (w.factors.price q).horizon
    Γ ⊢[PRAAx] under (frameDen q r r e) (outsideDivisor q r r e M * frameNum q r r e) (E*F)
      (ZT.ofNat (e*r)*w.shortInversePrice q -
        ZT.ofNat (E*(w.levelSaving q r r e M+e*r*w.cyclicSaving q))) := by
  intro E F
  let z := TerminalGainCofinalSource.data q.movingInputs cutoffCoordinate
    (movingOrder q.tailOrder) zero zero
  have he := (price_scales q guard).andE₁
  have hf := factorial_positive (Γ := Γ) (w.factors.price q).horizon
  have cap := (RationalCyclicAction.integer_cap (Γ := Γ) (cosetAllowance q) z.placeCount).andE₂
  have den : Γ ⊢[PRAAx] shortCapDen q ≐ shortDen q :=
    (congrMul cap (.eqRefl _)).eqTrans (one_mul _)
  have saved := w.reciprocal_savings q r r e M hN guard
  have rate := inverse_columns (e*r) (e*monus r r) he hf saved.andE₁ (w.cyclic_saving q hN guard)
    (w.short_inverse q hN guard) (paid one (-auxiliaryPrice q) (le_refl _))
  refine under_congr (Common.one_le_mul _ _ he hf)
    (congrMul (congrAp2 powF (.eqRefl _) den.eqSymm) (.eqRefl _)) (.eqRefl _) (.eqRefl _) ?_ rate
  apply ZT.derive
  simp only [E,ZT.toZ_sub,ZT.toZ_add,ZT.toZ_mul,ZT.toZ_ofNat,Q.mk_mul,Q.sound (monus_self r),
    Q.mk_zero,map_mul,map_zero]
  ring

#print axioms divided_inverse

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded.NormPair
