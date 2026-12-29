import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPlaneSurjectivity
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedCongruenceGain
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalShear

/-! # Lifting a packed shear solution to a matrix congruence

Read the solution at the working modulus and the label at its own base.
The resulting integer matrices satisfy the original local equation,
including the multiplier on the lifted label. -/

set_option autoImplicit false
set_option maxHeartbeats 930000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (matAdd integralRect_matAdd)
open RationalMatrixAlgebra (integralRect integralRect_matMul matMul)
open RationalMatrixScaling (integralRect_scaleMat)
open RationalMatrixValuation (modAt)
open RationalPrimeDivisibility (nat_integral)
open RationalSlicedFrame (solves)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q k m t W T Y Z y z : PTm n}

theorem localPack_rationalLift_self (hp : Γ ⊢[PRAAx] prime p)
    (hz : Γ ⊢[PRAAx] lt z (size (pw p k) m t)) :
    Γ ⊢[PRAAx] localPack p k m t (rationalLift (pw p k) m t z) ≐ z :=
  (localPack_rationalLift (pw p k) k m t z hp).eqTrans
    (changeBase_self (pw_one_le (le_trans Common.one_le_two hp.andE₁) k) hz)

theorem modAt_of_packed_affine (hp : Γ ⊢[PRAAx] prime p)
    (iw : Γ ⊢[PRAAx] integralRect p W m m) (it : Γ ⊢[PRAAx] integralRect p T t t)
    (iy : Γ ⊢[PRAAx] integralRect p Y m t) (iz : Γ ⊢[PRAAx] integralRect p Z m t)
    (hy : Γ ⊢[PRAAx] localPack p k m t Y ≐ y) (hz : Γ ⊢[PRAAx] localPack p k m t Z ≐ z)
    (eq : let P := pw p k
      Γ ⊢[PRAAx] add P m t (mul P m m t (localPack p k m m W) z) y ≐
        mul P m t t z (localPack p k t t T)) :
    Γ ⊢[PRAAx] modAt p k (matAdd (matMul W Z m m t) Y m t) (matMul Z T m t t) m t := by
  have iwz := integralRect_matMul _ _ _ _ _ _ hp iw iz
  have wz := (localPack_mul k hp iw iz).eqTrans (mul_eq _ _ _ _ (.eqRefl _) hz)
  have zt := (localPack_mul k hp iz it).eqTrans (mul_eq _ _ _ _ hz (.eqRefl _))
  refine modAt_of_localPack_eq hp (integralRect_matAdd _ _ _ _ _ hp iwz iy)
    (integralRect_matMul _ _ _ _ _ _ hp iz it) ?_
  exact (localPack_add k hp iwz iy).eqTrans ((add_eq _ _ _ wz hy).eqTrans (eq.eqTrans zt.eqSymm))

theorem solves_of_packed_shear (H R : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le one k)
    (iw : Γ ⊢[PRAAx] integralRect p W m m) (it : Γ ⊢[PRAAx] integralRect p T t t)
    (hz : Γ ⊢[PRAAx] lt z (size (pw p k) m t))
    (eq : let P := pw p k
      let A := localPack p k m m W
      Γ ⊢[PRAAx] add P m t (mul P m m t A z) (shearTarget q P m t A H R) ≐
        mul P m t t z (localPack p k t t T)) :
    Γ ⊢[PRAAx] solves p k H W T m t (matMul W (rationalLift q m t R) m m t)
      (rationalLift (pw p k) m t z) := by
  have ix := integral_rationalLift q m t R hp
  have iz := integral_rationalLift (pw p k) m t z hp
  have iy := integralRect_scaleMat _ _ _ _ _ hp (nat_integral p H hp)
    (integralRect_matMul _ _ _ _ _ _ hp iw ix)
  have hy := localPack_shearTarget H hp hk iw ix (localPack_rationalLift q k m t R hp)
  exact .andI iz (modAt_of_packed_affine hp iw it iy iz hy (localPack_rationalLift_self hp hz) eq)

#print axioms localPack_rationalLift_self
#print axioms modAt_of_packed_affine
#print axioms solves_of_packed_shear

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
