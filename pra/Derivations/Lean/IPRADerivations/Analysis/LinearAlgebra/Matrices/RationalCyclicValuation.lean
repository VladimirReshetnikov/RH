import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicIntegral
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPositiveDefiniteInverse
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalJacobi
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFactorialIntegral

/-! # Prime costs of cyclic differences

For an integral cyclic action U without fixed vectors, the determinant
of I−U divides the order of the action raised to the dimension. The
divisibility holds at every prime where U is integral. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 14000

namespace LeanProofs.IPRA.Analysis.RationalCyclicAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Valuation (val)
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (zeroMat matMul_zero_left matAdd_zero_right matAdd_congr_matEq)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalFactorialIntegral (value_natCode)
open RationalLocalInversion (scaleMat)
open RationalLocalJacobi (val_determinant_scaleMat_id)
open RationalLocalSmith (nonzero_multiply_iff)
open RationalMatrixAlgebra
open RationalPositiveDefiniteInverse (ratInv ratInv_mul_right)
open RationalPrimeValuation (nonzero value value_multiply congr_value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p N U A B d : PTm n}

theorem orbit_zero_of_period (period : Γ ⊢[PRAAx] matEq (power U d N) (identityMat d) d d)
    (free : Γ ⊢[PRAAx] nonzero (determinant (difference U d) d)) :
    Γ ⊢[PRAAx] matEq (orbitSum U d N) (zeroMat d d) d d := by
  let S := orbitSum U d N
  let V := difference U d
  let J := ratInv V d
  refine matEq_trans (matEq_symm (matMul_id_right S d d)) ?_
  refine matEq_trans (matMul_congr_right S d d d (matEq_symm (ratInv_mul_right V d free))) ?_
  refine matEq_trans (matEq_symm (matMul_assoc S V J d d d d)) ?_
  exact matEq_trans (matMul_congr_left J d d d (annihilate U d N period)) (matMul_zero_left d d d J)

theorem value_of_scalar_product (hp : Γ ⊢[PRAAx] prime p) (hN : Γ ⊢[PRAAx] le one N)
    (int : Γ ⊢[PRAAx] integralRect p B d d)
    (prod : Γ ⊢[PRAAx] matEq (matMul A B d d d) (scaleMat (natCode N) (identityMat d) d d) d d) :
    Γ ⊢[PRAAx] nonzero (determinant A d) ⋏
      zle (value p (determinant A d)) (ZT.ofNat (d*val p N)) := by
  have a := value_natCode p N hp hN
  have s := val_determinant_scaleMat_id p _ d hp a.andE₁
  have c := congr_value p _ _ hp s.andE₁ (rationalEq_trans (rationalEq_symm (determinant_matMul A B d))
    (determinant_congr_matEq _ _ d prod))
  have nz := (nonzero_multiply_iff _ _).andE₁.impE c.andE₁
  have m := value_multiply _ _ _ hp nz.andE₁ nz.andE₂
  have pos := integral_nonnegative _ _ _ hp (integralMatrix_of_integralRect int)
  refine .andI nz.andE₁ ?_
  ipra_zle zsl pos with ZT.toZ_eq m.andE₂ - ZT.toZ_eq c.andE₂ -
    ZT.toZ_eq s.andE₂ - 𝔞 d*ZT.toZ_eq a.andE₂

theorem difference_valuation (hp : Γ ⊢[PRAAx] prime p) (hN : Γ ⊢[PRAAx] le one N)
    (int : Γ ⊢[PRAAx] integralRect p U d d)
    (zeroSum : Γ ⊢[PRAAx] matEq (orbitSum U d N) (zeroMat d d) d d) :
    Γ ⊢[PRAAx] nonzero (determinant (difference U d) d) ⋏
      zle (value p (determinant (difference U d) d)) (ZT.ofNat (d*val p N)) := by
  apply value_of_scalar_product hp hN (primitive_integral p U d N hp int)
  refine matEq_trans (matEq_symm (matAdd_zero_right _ d d)) ?_
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ _ _) (matEq_symm zeroSum))
    (prefix_identity U d N)

/-- At most two factors, each counted twice, cost at most four
times the valuation of the order after division by the dimension. -/
theorem difference_budget {x y : ZT n} {e T δ : PTm n}
    (hp : Γ ⊢[PRAAx] prime p) (hN : Γ ⊢[PRAAx] le one N)
    (int : Γ ⊢[PRAAx] integralRect p U d d)
    (zeroSum : Γ ⊢[PRAAx] matEq (orbitSum U d N) (zeroMat d d) d d)
    (he : Γ ⊢[PRAAx] le e two)
    (h : Γ ⊢[PRAAx] zle (ZT.ofNat T*(x-y))
      (ZT.ofNat (d*δ)+ZT.ofNat (T*two*e)*value p (determinant (difference U d) d))) :
    Γ ⊢[PRAAx] zle (ZT.ofNat T*(x-y)) (ZT.ofNat d*ZT.ofNat (T*(num 4*val p N)+δ)) := by
  have v := (difference_valuation hp hN int zeroSum).andE₂
  ipra_zle zsl h + 𝔞 (T*two*e)*zsl v + 𝔞 (T*two*d*val p N)*sl he

#print axioms orbit_zero_of_period
#print axioms value_of_scalar_product
#print axioms difference_valuation
#print axioms difference_budget

end LeanProofs.IPRA.Analysis.RationalCyclicAction
