import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedProductIndex
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedIntertwiningKeys
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalProduct

/-! # Matrix product indices on canonical rational lifts

Reduce the two intertwining maps once. Every index on a canonical
lift is then a pair of packed products, including at the identity. -/

set_option autoImplicit false
set_option maxHeartbeats 920000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p k m P R i : PTm n}

theorem forwardKey_lift (hp : Γ ⊢[PRAAx] prime p)
    (ip : Γ ⊢[PRAAx] integralRect p P m m) (ir : Γ ⊢[PRAAx] integralRect p R m m)
    (hi : Γ ⊢[PRAAx] lt i (size (pw p k) m m)) :
    Γ ⊢[PRAAx] forwardKey p k m P R (rationalLift (pw p k) m m i) ≐
      sourceIndex (pw p k) m (localPack p k m m P) (localPack p k m m R) i := by
  have t := integral_rationalLift (pw p k) m m i hp
  have e := localPack_rationalLift_self hp hi
  exact congrPairT
    ((localPack_mul k hp ip t).eqTrans (mul_eq _ _ _ _ (.eqRefl _) e))
    ((localPack_mul k hp t ir).eqTrans (mul_eq _ _ _ _ e (.eqRefl _)))

theorem forwardKey_unit (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ip : Γ ⊢[PRAAx] integralRect p P m m) (ir : Γ ⊢[PRAAx] integralRect p R m m) :
    let q := pw p k
    Γ ⊢[PRAAx] forwardKey p k m P R (rationalLift q m m (unit q m)) ≐
      pairT (localPack p k m m P) (localPack p k m m R) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  refine (forwardKey_lift hp ip ir (unit_lt m (le_trans Common.one_le_two hq))).eqTrans ?_
  exact congrPairT (mul_unit hq (localPack_lt _ _ _ _ hp)) (unit_mul hq (localPack_lt _ _ _ _ hp))

theorem reverseKey_lift (hp : Γ ⊢[PRAAx] prime p)
    (ip : Γ ⊢[PRAAx] integralRect p P m m) (ir : Γ ⊢[PRAAx] integralRect p R m m)
    (hi : Γ ⊢[PRAAx] lt i (size (pw p k) m m)) :
    Γ ⊢[PRAAx] reverseKey p k m P R (rationalLift (pw p k) m m i) ≐
      targetIndex (pw p k) m (localPack p k m m P) (localPack p k m m R) i := by
  have t := integral_rationalLift (pw p k) m m i hp
  have e := localPack_rationalLift_self hp hi
  exact congrPairT
    ((localPack_mul k hp t ip).eqTrans (mul_eq _ _ _ _ e (.eqRefl _)))
    ((localPack_mul k hp ir t).eqTrans (mul_eq _ _ _ _ (.eqRefl _) e))

theorem reverseKey_unit (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ip : Γ ⊢[PRAAx] integralRect p P m m) (ir : Γ ⊢[PRAAx] integralRect p R m m) :
    let q := pw p k
    Γ ⊢[PRAAx] reverseKey p k m P R (rationalLift q m m (unit q m)) ≐
      pairT (localPack p k m m P) (localPack p k m m R) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  refine (reverseKey_lift hp ip ir (unit_lt m (le_trans Common.one_le_two hq))).eqTrans ?_
  exact congrPairT (unit_mul hq (localPack_lt _ _ _ _ hp)) (mul_unit hq (localPack_lt _ _ _ _ hp))

#print axioms forwardKey_lift
#print axioms forwardKey_unit
#print axioms reverseKey_lift
#print axioms reverseKey_unit

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
