import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceTensorField

/-! # Recover a tensor residue from a nilpotent error -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra

open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (subst_cell)
open RationalBlockRank (regular_comm)
open RationalBlockTriangular (zeroMat zeroMat_at subst_zeroMat)
open RationalDivision (rationalEq_of_eq)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub matSub_congr_matEq matSub_self)
open RationalMatrixValuation (nilpotentAt commute_of_nilpotent bound boundRow of_equal)
open RationalPrimeSumFloor (subst_atLeast)
open RationalPrimeValuationOrder (atLeast_of_rationalEq_zero)
open RationalStarAlgebraTraceForm (isCommRatAlg inRegAlg regRep algCoords blockMetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E F a b P L y h k p d : PTm n}

theorem residue_of_equal (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] matEq P (blockMetric (regRep F k y) h k) (h*k) (h*k)) :
    Γ ⊢[PRAAx] hasResidue p F P h k := by
  have z : Γ ⊢[PRAAx] bound p (zeroMat (h*k) (h*k)) (h*k) (h*k) (ZT.ofNat one) := by
    unfold bound boundRow
    ipra_enter [hi,hj] using [subst_atLeast,subst_cell,subst_zeroMat]
    exact atLeast_of_rationalEq_zero _ _ _ (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hj))
  refine .exI y ?_
  simp only [subst_blockResidue,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  exact of_equal hp (matEq_trans (matSub_congr_matEq eq (matEq_refl _ _ _)) (matSub_self _ _ _)) z

/-- The repeated block in the conclusion is read back from P and can differ
from the approximating block supplied in the hypothesis. -/
theorem residue_of_nilpotent (hp : Γ ⊢[PRAAx] prime p) (pos : Γ ⊢[PRAAx] le one (h*k))
    (s : Γ ⊢[PRAAx] isCommRatAlg E a h) (t : Γ ⊢[PRAAx] isCommRatAlg F b k)
    (inv : Γ ⊢[PRAAx] matEq (matMul L a one h one) (identityMat one) one one)
    (reg : Γ ⊢[PRAAx] inRegAlg (tensorBasis E F h k) (simpleTensor a b h k) (h*k) P)
    (e : Γ ⊢[PRAAx] idempotent P (h*k))
    (near : Γ ⊢[PRAAx] nilpotentAt p (matSub P (blockMetric (regRep F k y) h k) (h*k) (h*k))
      (h*k) d) : Γ ⊢[PRAAx] hasResidue p F P h k := by
  have ap := regular_comm (tensor_commutative s t pos) (right_regular y s t pos) reg
  have comm := commute_of_nilpotent hp near e ap
    (block_commutes (regRep F k y) (matMul a L h one h) h k)
  exact residue_of_equal hp (restrict_block s pos inv reg comm)

#print axioms residue_of_equal
#print axioms residue_of_nilpotent

end LeanProofs.IPRA.Analysis.RationalMetricGraph
