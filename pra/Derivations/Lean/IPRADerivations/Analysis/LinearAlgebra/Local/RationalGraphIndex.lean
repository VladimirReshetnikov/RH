import IPRADerivations.Analysis.LinearAlgebra.Local.RationalGraphColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalJacobi

/-! # Simultaneous optimal clearing by an integral graph basis

The upper block S of a saturated basis for the graph of B clears B
over the integers. For each prime, every local clearing factors through
S with integral coefficients at that prime. Thus the one determinant
has exactly the optimal local valuation at every prime. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalGraphColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalBlockMatrices (vcatMat integralRect_vcatMat)
open RationalBlockTriangular (matMul_vcat_left matEq_vcatMat)
open RationalDeterminantPrimeFloor (integral_nonnegative)
open RationalIndependentColumns (right_of_equal_width)
open RationalIntegralBlocks (integerRect integral_of_integer integer_of_rectTests rectTests)
open RationalLocalClearing (clearCost colClearMat colClearMat_integral colClearMat_clears
  colClearMat_det_val colClearMat_optimal)
open RationalLocalJacobi (det_val_split_mul)
open RationalMatrixAlgebra
open RationalPrimeValuation (value)
open RationalPrimeValuationOrder (zle_antisymm)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {ℓ B T q p k : PTm n}

theorem clears_at (B q p : PTm n) (hℓ : Γ ⊢[PRAAx] prime ℓ) :
    Γ ⊢[PRAAx] integralRect ℓ (matMul B (S B q p) q p p) q p := by
  ipra_rcases spec (Γ := Γ) B q p as ⟨_,iy,_,_,eq,_⟩
  exact integralRect_congr_matEq _ _ _ _ _ hℓ (wellFormedRect_matMul _ _ _ _ _) eq
    (integral_of_integer hℓ iy)

theorem clears (B q p : PTm n) :
    Γ ⊢[PRAAx] integerRect (matMul B (S B q p) q p p) q p := by
  apply integer_of_rectTests
  ipra_enter [_bound,hℓ] using [rectTests,subst_prime,subst_integralRect,subst_matMul,subst_S]
  exact clears_at _ _ _ hℓ

/-- Read the coordinates of a local solution T from the stack of T and B T. -/
theorem integral_factor (hℓ : Γ ⊢[PRAAx] prime ℓ)
    (it : Γ ⊢[PRAAx] integralRect ℓ T p k)
    (ibt : Γ ⊢[PRAAx] integralRect ℓ (matMul B T q p k) q k) :
    let C := matMul (D B q p) (vcatMat T (matMul B T q p k) p q k) p (p+q) k
    Γ ⊢[PRAAx] integralRect ℓ C p k ⋏ matEq T (matMul (S B q p) C p p k) p k := by
  intro C
  ipra_rcases spec (Γ := Γ) B q p as ⟨_,_,id,inv,eq,_⟩
  refine .andI (integralRect_matMul _ _ _ _ _ _ hℓ (integral_of_integer hℓ id)
    (integralRect_vcatMat _ _ _ _ _ _ it ibt)) ?_
  let R := D B q p
  let F := graph B q p
  let U := S B q p
  have stack := matEq_trans (matMul_vcat_left (identityMat p) B U p q p p)
    (matEq_vcatMat (matMul_id_left U p p) eq)
  have left := matEq_trans (matMul_assoc R F U p (p+q) p p)
    (matEq_trans (matMul_congr_right R p (p+q) p stack) inv)
  have right := right_of_equal_width (.eqRefl _) left
  have image := matEq_trans (matMul_vcat_left (Γ := Γ) (identityMat p) B T p q p k)
    (matEq_vcatMat (matMul_id_left T p k) (matEq_refl _ q k))
  have read := matEq_trans (matMul_assoc R F T p (p+q) p k)
    (matMul_congr_right R p (p+q) k image)
  exact matEq_trans (matEq_symm (matMul_id_left T p k))
    (matEq_trans (matMul_congr_left T p p k (matEq_symm right))
      (matEq_trans (matMul_assoc U _ T p p p k) (matMul_congr_right U p p k read)))

theorem index (B q p : PTm n) (hℓ : Γ ⊢[PRAAx] prime ℓ) :
    Γ ⊢[PRAAx] ZT.eq (value ℓ (determinant (S B q p) p)) (ZT.ofNat (clearCost ℓ B q p)) := by
  ipra_rcases spec (Γ := Γ) B q p as ⟨is,_,_,_,_,nz⟩
  refine zle_antisymm ?_ (colClearMat_optimal ℓ B _ q p hℓ (integral_of_integer hℓ is) nz
    (clears_at B q p hℓ))
  have fac := integral_factor hℓ (colClearMat_integral ℓ B q p hℓ) (colClearMat_clears ℓ B q p hℓ)
  have det := colClearMat_det_val ℓ B q p hℓ
  have split := det_val_split_mul hℓ fac.andE₂ det.andE₁
  have nn := integral_nonnegative ℓ _ p hℓ (integralMatrix_of_integralRect fac.andE₁)
  ipra_zle zsl nn with ZT.toZ_eq split.andE₂ - ZT.toZ_eq det.andE₂

#print axioms clears
#print axioms integral_factor
#print axioms index

end LeanProofs.IPRA.Analysis.RationalGraphColumns
