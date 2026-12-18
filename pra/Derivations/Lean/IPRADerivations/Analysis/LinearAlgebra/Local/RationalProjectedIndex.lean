import IPRADerivations.Analysis.LinearAlgebra.Local.RationalProjectedCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalSectionIndex

/-! # Exact restricted clearing cost from an unprojected target

For the integral quotient map U of the stacked rows VᵀH and B,
the cost on ker B of the metric projection onto V is exactly

  rowLatticeVal p (U V) − rowLatticeVal p V.

The two matrices in the difference do not depend on p. No condition on
H outside the target, or independence of the equations in B, is used. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalProjectedQuotient

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open RationalBlockTriangular (zeroMat)
open RationalFullRankSolver (fullColumns full_of_left_inverse)
open RationalIntegralBlocks (integral_of_integer)
open RationalIntegralSplitting (head nullity head_full)
open RationalLiftCompression (full_of_gram)
open RationalLocalClearing (projectedTarget projected_target_cost restrictionCost)
open RationalLocalLattice (rowBasis rowBasisCoord rowBasisSpan rowBasisCoord_integral
  rowBasisSpan_integral rowBasis_span_eq rowBasis_det_val width_le rowLatticeVal subst_rowLatticeVal
  index_of_section local_rank)
open RationalLocalOptimalCarry (rowLatticeVal_mul_right rowLatticeVal_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram metricProjector)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p H V B m k b : PTm n}

def sectionMap (p H V B m k b : PTm n) :=
  let d := nullity B b m
  matMul (rowBasisCoord p (head B b m) m d) (lift H V B m k b) d m (width H V B m k b)

def charge (p H V B m k b : PTm n) :=
  let q := width H V B m k b
  let W := matMul (rows H V B m k b) V q m k
  rowLatticeVal p W q k + -rowLatticeVal p V m k

ipra_subst charge [ZT.subst_add,ZT.subst_neg,subst_rowLatticeVal,subst_matMul,subst_rows,subst_width]

variable (hp : Γ ⊢[PRAAx] prime p)
  (nz : Γ ⊢[PRAAx] nonzero (determinant (metricGram H V m k) k))
  (bv : Γ ⊢[PRAAx] matEq (matMul B V b m k) (zeroMat b k) b k)

include hp nz bv

theorem inverse :
    let d := nullity B b m
    let A := projectedTarget p H V (head B b m) m k d
    let T := sectionMap p H V B m k b
    let q := width H V B m k b
    Γ ⊢[PRAAx] matEq (matMul (matMul A T k d q) (test p H V B m k b) k q k) (identityMat k) k k := by
  have e := lift_target hp nz bv
  have act := on_source H V k hp e.andE₁
  exact matEq_trans (matMul_assoc _ _ _ _ _ _ _)
    (matEq_trans (matMul_congr_right _ _ _ _ (matMul_assoc _ _ _ _ _ _ _))
      (matEq_trans act (matEq_trans (matMul_congr_right _ _ _ _ e.andE₂) (on_target hp nz).andE₂)))

theorem test_cost :
    let d := nullity B b m
    let q := width H V B m k b
    Γ ⊢[PRAAx] ZT.eq (rowLatticeVal p (test p H V B m k b) q k)
      (ZT.ofNat (restrictionCost p (metricProjector H V m k) (head B b m) m m d)) := by
  let F := head B b m
  let d := nullity B b m
  have wd := width_le (head_full (Γ := Γ) B b m)
  have ij := integral (Γ := Γ) H V B m k b
  have iu := integral_of_integer hp ij.andE₁
  have it := integralRect_matMul _ _ _ _ _ _ hp (rowBasisCoord_integral p F m d hp wd)
    (integral_of_integer hp ij.andE₂)
  have iy := integralRect_matMul _ _ _ _ _ _ hp iu
    (rowBasisSpan_integral p V m k hp (width_le (full_of_gram nz)))
  have clear := integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_matMul _ _ _ _ _)
    (through_test hp nz bv) (integralRect_matMul _ _ _ _ _ _ hp iu (rowBasisSpan_integral p F m d hp wd))
  have idx := index_of_section hp it (inverse hp nz bv) iy clear
  exact ZT.derive ((ZT.toZ_eq idx).trans (by
    rw [ZT.toZ_ofNat,ZT.toZ_ofNat]
    exact congrArg Groth.ι (Q.sound (projected_target_cost hp nz F d)).symm))

theorem charge_eq_cost :
    Γ ⊢[PRAAx] ZT.eq (charge p H V B m k b)
      (ZT.ofNat (restrictionCost p (metricProjector H V m k) (head B b m) m m (nullity B b m))) := by
  let q := width H V B m k b
  let U := rows H V B m k b
  let Y := test p H V B m k b
  let D := rowBasis p V m k
  have fy := full_of_left_inverse (inverse hp nz bv)
  have fv := full_of_gram nz
  have wd := width_le fv
  have det := rowBasis_det_val p V m k hp wd (local_rank hp fv)
  have prod := rowLatticeVal_mul_right p Y D q k hp (width_le fy) (local_rank hp fy) det.andE₁
  have eq := matEq_trans (matMul_assoc U _ D q m k k)
    (matMul_congr_right U q m k (matEq_symm (rowBasis_span_eq p V m k hp wd)))
  have read := rowLatticeVal_congr_matEq p _ _ q k hp (width_le fy) eq prod.andE₁
  apply ZT.derive
  have r := ZT.toZ_eq read.andE₂
  change ZT.toZ Γ (rowLatticeVal p (matMul Y D q k k) q k) = _ at r
  change ZT.toZ Γ (rowLatticeVal p (matMul U V q m k) q k + -rowLatticeVal p V m k) = _
  rw [ZT.toZ_add,ZT.toZ_neg,← r,ZT.toZ_eq prod.andE₂,ZT.toZ_add]
  linear_combination ZT.toZ_eq det.andE₂ + ZT.toZ_eq (test_cost hp nz bv)

#print axioms inverse
#print axioms test_cost
#print axioms charge_eq_cost

end LeanProofs.IPRA.Analysis.RationalProjectedQuotient
