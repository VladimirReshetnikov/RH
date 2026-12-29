import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedKeyTranslation
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRightProductIndex

/-! # Right translation of matching indices

Multiplying on the right by a matched pair of units carries the two tests at the
identity to the tests at that pair. Both equations hold on every
code in the finite square matrix space. -/

set_option autoImplicit false
set_option maxHeartbeats 1370000
set_option maxRecDepth 21500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalMatrixAlgebra (integralRect)

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p k m P R X Y L K Z : PTm n}

theorem forwardKey_right (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ip : Γ ⊢[PRAAx] integralRect p P m m) (ir : Γ ⊢[PRAAx] integralRect p R m m)
    (bx : Γ ⊢[PRAAx] basisChange (pw p k) m X L)
    (by' : Γ ⊢[PRAAx] basisChange (pw p k) m Y K)
    (eq : Γ ⊢[PRAAx] forwardKey p k m P R (rationalLift (pw p k) m m X) ≐
      reverseKey p k m P R (rationalLift (pw p k) m m Y))
    (hz : Γ ⊢[PRAAx] lt Z (size (pw p k) m m)) :
    let q := pw p k
    let tag := fun i => forwardKey p k m P R (rationalLift q m m i)
    Γ ⊢[PRAAx] eqb (tag (mul q m m m Z X)) (tag X) ≐ eqb (tag Z) (tag (unit q m)) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have l := forwardKey_lift hp ip ir bx.andE₁
  have r := reverseKey_lift hp ip ir by'.andE₁
  have both := l.eqSymm.eqTrans (eq.eqTrans r)
  have link := (snd_pair _ _).eqSymm.eqTrans both.sndE
  have hit := forwardKey_lift hp ip ir (mul_lt m m m Z X (le_trans Common.one_le_two hq))
  exact ipra_chain [Common.congrEqb hit l,
    sourceIndex_right Z hq (localPack_lt k m m P hp) (localPack_lt k m m R hp)
      (basisChange_reverse hq bx) (basisChange_reverse hq by') link,
    ← Common.congrEqb (forwardKey_lift hp ip ir hz) (forwardKey_unit hp hk ip ir)]

theorem reverseKey_right (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (ip : Γ ⊢[PRAAx] integralRect p P m m) (ir : Γ ⊢[PRAAx] integralRect p R m m)
    (bx : Γ ⊢[PRAAx] basisChange (pw p k) m X L)
    (by' : Γ ⊢[PRAAx] basisChange (pw p k) m Y K)
    (eq : Γ ⊢[PRAAx] forwardKey p k m P R (rationalLift (pw p k) m m X) ≐
      reverseKey p k m P R (rationalLift (pw p k) m m Y))
    (hz : Γ ⊢[PRAAx] lt Z (size (pw p k) m m)) :
    let q := pw p k
    let tag := fun i => reverseKey p k m P R (rationalLift q m m i)
    Γ ⊢[PRAAx] eqb (tag (mul q m m m Z Y)) (tag Y) ≐ eqb (tag Z) (tag (unit q m)) := by
  have hq := le_trans hp.andE₁ (le_base_pw hk)
  have l := forwardKey_lift hp ip ir bx.andE₁
  have r := reverseKey_lift hp ip ir by'.andE₁
  have both := l.eqSymm.eqTrans (eq.eqTrans r)
  have link := (fst_pair _ _).eqSymm.eqTrans both.fstE
  have hit := reverseKey_lift hp ip ir (mul_lt m m m Z Y (le_trans Common.one_le_two hq))
  exact ipra_chain [Common.congrEqb hit r,
    targetIndex_right Z hq (localPack_lt k m m P hp) (localPack_lt k m m R hp)
      (basisChange_reverse hq bx) (basisChange_reverse hq by') link,
    ← Common.congrEqb (reverseKey_lift hp ip ir hz) (reverseKey_unit hp hk ip ir)]

#print axioms forwardKey_right
#print axioms reverseKey_right

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
