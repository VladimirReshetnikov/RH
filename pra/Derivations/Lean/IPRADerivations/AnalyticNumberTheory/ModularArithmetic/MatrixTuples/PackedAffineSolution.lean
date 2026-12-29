import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNaturalCongruence
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalAgreement
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalProduct
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedRationalSum
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.PackedSylvesterFiber

/-! # Counting affine Sylvester fibers from a rational solution

A solution Z of W Z + Y = Z T may have denominators at p. Clear Z
by one prime power and use the same multiplier on Y. At every
precision the resulting affine fiber has the homogeneous count.
The multiplier need not be a unit modulo the chosen modulus. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 19500

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra
open Primes (prime)
open LeanProofs.IPRA.Analysis
open RationalBlockTriangular (matAdd matAdd_congr_matEq integralRect_matAdd)
open RationalLocalInversion (clearMatExp)
open RationalMatrixAlgebra (matMul matEq matEq_symm matEq_refl matEq_trans integralRect
  subst_integralRect integralRect_matMul)
open RationalMatrixDistributivity (scaleMat_add)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_mul_left scaleMat_mul_right
  integralRect_scaleMat)
open RationalMatrixValuation (modAt eqAt transAt scaleAt pPow_code integral_of_scaled_bound
  bound_mono clear_bound)
open RationalPrimeDivisibility (nat_integral)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p k m t W T Y Z a e : PTm n}

theorem localPack_affine (hp : Γ ⊢[PRAAx] prime p)
    (iw : Γ ⊢[PRAAx] integralRect p W m m) (it : Γ ⊢[PRAAx] integralRect p T t t)
    (iy : Γ ⊢[PRAAx] integralRect p Y m t) (iz : Γ ⊢[PRAAx] integralRect p Z m t)
    (eq : Γ ⊢[PRAAx] modAt p k (matAdd (matMul W Z m m t) Y m t) (matMul Z T m t t) m t) :
    let q := pw p k
    let X := localPack p k m t Z
    Γ ⊢[PRAAx] add q m t (mul q m m t (localPack p k m m W) X) (localPack p k m t Y) ≐
      mul q m t t X (localPack p k t t T) := by
  have wz := integralRect_matMul _ _ _ _ _ _ hp iw iz
  have left := integralRect_matAdd _ _ _ _ _ hp wz iy
  have right := integralRect_matMul _ _ _ _ _ _ hp iz it
  exact ipra_chain [← add_eq _ _ _ (localPack_mul k hp iw iz) (.eqRefl _),
    ← localPack_add k hp wz iy, localPack_eq_of_modAt hp left right eq, localPack_mul k hp iz it]

theorem affine_count_modAt (hp : Γ ⊢[PRAAx] prime p)
    (iw : Γ ⊢[PRAAx] integralRect p W m m) (it : Γ ⊢[PRAAx] integralRect p T t t)
    (iy : Γ ⊢[PRAAx] integralRect p Y m t) (iz : Γ ⊢[PRAAx] integralRect p Z m t)
    (eq : Γ ⊢[PRAAx] modAt p k (matAdd (matMul W Z m m t) Y m t) (matMul Z T m t t) m t) :
    let A := localPack p k m m W
    let B := localPack p k t t T
    Γ ⊢[PRAAx] affineHomCount (pw p k) m t A B (localPack p k m t Y) ≐
      homCount (pw p k) m t A B :=
  affine_homCount (pw_one_le (le_trans Common.one_le_two hp.andE₁) k)
    (localPack_affine hp iw it iy iz eq)

theorem scaled_affine_count (hp : Γ ⊢[PRAAx] prime p)
    (iw : Γ ⊢[PRAAx] integralRect p W m m) (it : Γ ⊢[PRAAx] integralRect p T t t)
    (iy : Γ ⊢[PRAAx] integralRect p Y m t)
    (iz : Γ ⊢[PRAAx] integralRect p (scaleMat (natCode a) Z m t) m t)
    (eq : Γ ⊢[PRAAx] modAt p k (matAdd (matMul W Z m m t) Y m t) (matMul Z T m t t) m t) :
    let A := localPack p k m m W
    let B := localPack p k t t T
    let X := localPack p k m t (scaleMat (natCode a) Y m t)
    Γ ⊢[PRAAx] affineHomCount (pw p k) m t A B X ≐ homCount (pw p k) m t A B := by
  have left := matEq_trans
    (matAdd_congr_matEq (scaleMat_mul_left (natCode a) W Z m m t (Γ := Γ))
      (matEq_refl (scaleMat (natCode a) Y m t) m t))
    (matEq_symm (scaleMat_add _ _ _ _ _))
  have scaled := transAt hp (eqAt hp left) (transAt hp (scaleAt a hp eq)
    (eqAt hp (matEq_symm (scaleMat_mul_right (natCode a) Z T m t t))))
  exact affine_count_modAt hp iw it (integralRect_scaleMat _ _ _ _ _ hp (nat_integral p a hp) iy)
    iz scaled

theorem cleared_affine_count (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (iw : Γ ⊢[PRAAx] integralRect p W m m) (it : Γ ⊢[PRAAx] integralRect p T t t)
    (iy : Γ ⊢[PRAAx] integralRect p Y m t)
    (he : Γ ⊢[PRAAx] le (clearMatExp p Z m t) e)
    (eq : Γ ⊢[PRAAx] matEq (matAdd (matMul W Z m m t) Y m t) (matMul Z T m t t) m t) :
    let A := localPack p k m m W
    let B := localPack p k t t T
    let X := localPack p k m t (scaleMat (natCode (pw p e)) Y m t)
    Γ ⊢[PRAAx] affineHomCount (pw p k) m t A B X ≐ homCount (pw p k) m t A B := by
  refine scaled_affine_count hp iw it iy ?_ (eqAt hp eq)
  ipra_rw [← pPow_code p e] using [subst_integralRect,subst_scaleMat]
  exact integral_of_scaled_bound (s := ⟨zero,e⟩) hp (bound_mono
    (le_congr (zero_add _).eqSymm (zero_add _).eqSymm he) (clear_bound Z m t hp))

#print axioms localPack_affine
#print axioms affine_count_modAt
#print axioms scaled_affine_count
#print axioms cleared_affine_count

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
