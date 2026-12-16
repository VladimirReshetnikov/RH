import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalParallelogram
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.NaturalProducts

/-! # The parallelogram identity for equal Gram matrices

The identity holds entrywise, including the mixed products of distinct
columns. Neither symmetry nor positivity of the form is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.Analysis.RationalGramDifference

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose)
open GaussianRationalSyntheticBounds (natCode natCode_congr subst_natCode)
open RationalMatrixAlgebra
open RationalBlockTriangular (matNeg matNeg_at matAdd matAdd_at matAdd_congr_matEq subst_matAdd)
open RationalLocalExceptional (matMul_add_left matMul_add_right matMul_neg_left matMul_neg_right)
open RationalLocalInversion (scaleMat scaleMat_at subst_scaleMat)
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram matSub subst_matSub
  transpose_matAdd transpose_matNeg)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (add multiply negative)
open RationalAlgebra (multiply_commutative multiply_congr add_commutative add_congr negative_involution)
open RationalDivision (rationalEq_of_eq rationalEq_refl rationalEq_symm rationalEq_trans
  rationalEq_add_congr rationalEq_negative_congr rationalEq_recode multiply_one_left)
open RationalNaturalProducts (multiply_split_nat)
open private paired from IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalParallelogram

variable {n : ℕ} {Γ : List (Fm PTm n)} {b m i j : PTm n}

private def cross (G X Y b m i j : PTm n) :=
  cell (matMul (matMul (transpose X b m) G m b b) Y m b m) i j

private theorem sum_at (G X Y b : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell (metricGram G (matAdd X Y b m) b m) i j)
      (add (add (cross G X X b m i j) (cross G X Y b m i j))
        (add (cross G Y X b m i j) (cross G Y Y b m i j))) := by
  let L := matMul (transpose X b m) G m b b
  let R := matMul (transpose Y b m) G m b b
  have left := matEq_trans (matMul_congr_left G m b b (transpose_matAdd (Γ := Γ) X Y b m))
    (matMul_add_left _ _ _ _ _ _)
  have both := matEq_trans (matMul_congr_left (matAdd X Y b m) m b m left)
    (matEq_trans (matMul_add_left L R _ _ _ _)
      (matAdd_congr_matEq (matMul_add_right L X Y m b m) (matMul_add_right R X Y m b m)))
  refine rationalEq_trans (matEq_at both hi hj) (rationalEq_of_eq ?_)
  exact (matAdd_at _ _ _ _ _ _ hi hj).eqTrans
    (add_congr (matAdd_at _ _ _ _ _ _ hi hj) (matAdd_at _ _ _ _ _ _ hi hj))

private theorem neg_left (G X Y b : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cross G (matNeg X b m) Y b m i j) (negative (cross G X Y b m i j)) := by
  have left := matEq_trans (matMul_congr_left G m b b (transpose_matNeg (Γ := Γ) X b m))
    (matMul_neg_left _ _ _ _ _)
  have both := matEq_trans (matMul_congr_left Y m b m left) (matMul_neg_left _ _ _ _ _)
  exact rationalEq_trans (matEq_at both hi hj) (rationalEq_of_eq (matNeg_at _ _ _ _ _ hi hj))

private theorem neg_right (G X Y b : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cross G X (matNeg Y b m) b m i j) (negative (cross G X Y b m i j)) :=
  rationalEq_trans (matEq_at (matMul_neg_right _ _ _ _ _) hi hj)
    (rationalEq_of_eq (matNeg_at _ _ _ _ _ hi hj))

private theorem four (a : PTm n) :
    Γ ⊢[PRAAx] rationalEq (multiply (natCode (num 4)) a) (add (add a a) (add a a)) := by
  have oneA := rationalEq_trans (rationalEq_of_eq (multiply_one_left (Γ := Γ) a)) (rationalEq_recode a)
  have twice := rationalEq_trans (rationalEq_of_eq (multiply_split_nat a one one))
    (rationalEq_add_congr oneA oneA)
  refine rationalEq_trans (rationalEq_of_eq ?_) (rationalEq_add_congr twice twice)
  exact (multiply_congr (natCode_congr (by ipra_ring)) (.eqRefl a)).eqTrans
    (multiply_split_nat a (one+one) (one+one))

private theorem pair_at (G X Y b m : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (metricGram G X b m) (metricGram G Y b m) m m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rationalEq (cell (matAdd (metricGram G (matSub X Y b m) b m)
      (metricGram G (matAdd X Y b m) b m) m m) i j)
      (cell (scaleMat (natCode (num 4)) (metricGram G X b m) m m) i j) := by
  have sq := rationalEq_trans (neg_left G Y (matNeg Y b m) b hi hj)
    (rationalEq_trans (rationalEq_negative_congr (neg_right G Y Y b hi hj))
      (rationalEq_trans (rationalEq_of_eq (negative_involution _)) (rationalEq_recode _)))
  have sub := rationalEq_trans (sum_at G X (matNeg Y b m) b hi hj)
    (rationalEq_add_congr (rationalEq_add_congr (rationalEq_refl _) (neg_right G X Y b hi hj))
      (rationalEq_add_congr (neg_left G Y X b hi hj) sq))
  refine rationalEq_trans (rationalEq_of_eq ((matAdd_at _ _ _ _ _ _ hi hj).eqTrans
    (add_commutative _ _))) ?_
  refine rationalEq_trans (rationalEq_add_congr (sum_at G X Y b hi hj) sub)
    (rationalEq_trans (paired _ _ _ _) ?_)
  have e := matEq_at eq hi hj
  exact rationalEq_trans (rationalEq_add_congr (rationalEq_refl _) (rationalEq_symm (rationalEq_add_congr e e)))
    (rationalEq_symm (rationalEq_trans (rationalEq_of_eq (scaleMat_at _ _ _ _ _ _ hi hj)) (four _)))

theorem parallelogram (G X Y b m : PTm n)
    (eq : Γ ⊢[PRAAx] matEq (metricGram G X b m) (metricGram G Y b m) m m) :
    Γ ⊢[PRAAx] matEq (matAdd (metricGram G (matSub X Y b m) b m)
      (metricGram G (matAdd X Y b m) b m) m m)
      (scaleMat (natCode (num 4)) (metricGram G X b m) m m) m m := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [eq] using [subst_matEq,subst_rationalEq,subst_cell,subst_matSub,
    subst_metricGram,subst_matAdd,subst_scaleMat,subst_natCode]
  exact pair_at _ _ _ _ _ eq hi hj

#print axioms parallelogram

end LeanProofs.IPRA.Analysis.RationalGramDifference
