import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedThroughMaps
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedOppositeLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedBlockTransport
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalShearTransport

/-! # Lifting a transported shear word

A lift of L z Q agrees with the product of the integral matrices
modulo the full word modulus. This precision is needed before
division by the denominator of a fractional move. -/

set_option autoImplicit false
set_option maxHeartbeats 1440000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra


open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (matAdd zeroMat)
open RationalMatrixAlgebra
open RationalMatrixValuation
open RationalRadicalConjugacy (embed)
open RationalSlicedFrame

variable {n : ℕ} {Γ : List (Fm PTm n)}
  {p k m b c r t l j P B U X Y Z V F G z L Q : PTm n}

theorem rationalLift_through (hp : Γ ⊢[PRAAx] prime p)
    (il : Γ ⊢[PRAAx] integralRect p L c b) (iq : Γ ⊢[PRAAx] integralRect p Q r t)
    (hz : Γ ⊢[PRAAx] lt z (size (pw p k) b r)) :
    let M := pw p k
    let y := through M c b r t (localPack p k c b L) z (localPack p k r t Q)
    Γ ⊢[PRAAx] modAt p k (matMul L (matMul (rationalLift M b r z) Q b r t) c b t)
      (rationalLift M c t y) c t := by
  intro M y
  have h := pw_one_le (le_trans Common.one_le_two hp.andE₁) k
  have iz := integral_rationalLift M b r z hp
  have i := integralRect_matMul _ _ _ _ _ _ hp iz iq
  have e := (localPack_mul k hp iz iq).eqTrans
    (mul_eq M b r t (localPack_rationalLift_self hp hz) (.eqRefl _))
  refine modAt_of_localPack_eq hp (integralRect_matMul _ _ _ _ _ _ hp il i)
    (integral_rationalLift M c t y hp) ?_
  have hy : Γ ⊢[PRAAx] lt y (size M c t) := through_lt _ _ _ _ _ _ _ h
  exact ipra_chain [localPack_mul k hp il i,mul_eq M c b t (.eqRefl _) e,
    ← localPack_rationalLift_self hp hy]

theorem transported_opposite (hp : Γ ⊢[PRAAx] prime p) (hk : Γ ⊢[PRAAx] le one k)
    (d : Γ ⊢[PRAAx] plane p l j P m c t X Y Z V)
    (g : Γ ⊢[PRAAx] respects p k m r c U X G)
    (f : Γ ⊢[PRAAx] respects p k m t b V B F)
    (ib : Γ ⊢[PRAAx] integralRect p B m b) (iu : Γ ⊢[PRAAx] integralRect p U r m)
    (hz : Γ ⊢[PRAAx] lt z (size (pw p k) b r)) :
    let M := pw p k
    let w := through M c b r t (packedBlock p k Y B F m c b) z (packedBlock p k U Z G m r t)
    let H := embed B U (rationalLift M b r z) m b r
    let J := embed X V (rationalLift M c t (sub M c t zero w)) m c t
    Γ ⊢[PRAAx] modAt p k (matAdd J (matMul (matMul F H m m m) G m m m) m m)
      (zeroMat m m) m m := by
  intro M w H J
  have h := embed_transport hp d g f ib iu (integral_rationalLift M b r z hp)
  unfold plane at d
  ipra_obtain ⟨ix,iy,id,iv,_⟩ := d
  have e := rationalLift_through hp (compress_integral hp iy ib f.andE₁)
    (compress_integral hp iu id g.andE₁) hz
  have a := transAt hp h (rightAt hp (leftAt hp ix e) iv)
  have hw : Γ ⊢[PRAAx] lt w (size M c t) :=
    through_lt _ _ _ _ _ _ _ (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)
  exact transAt hp (addAt hp (eqAt hp (matEq_refl J m m)) a) (embed_rationalLift_opposite hp hk ix iv hw)

#print axioms rationalLift_through
#print axioms transported_opposite

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
