import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGramShear
import IPRADerivations.Core.LogicTactics

/-! # Column addition by an upper triangular shear

The first block X is fixed. The second block changes from Y to X C + Y,
which preserves the Gram determinant for any ambient form. -/

set_option autoImplicit false
set_option maxHeartbeats 540000

namespace LeanProofs.IPRA.Analysis.RationalColumnShear

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockMatrices (hcatMat hcatMat_left hcatMat_right subst_hcatMat)
open RationalBlockTriangular (blockUpperTri matAdd subst_matAdd matAdd_at matAdd_congr_matEq
  matAdd_zero_right matEq_hcatMat matMul_hcat_vcat matMul_zero_right)
open RationalDivision (rationalEq_of_eq rationalEq_trans)
open RationalGramShear (gram_shear)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLocalLattice (matMul_hcat_right)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem add_at (A B C D : PTm n) {b p q i j : PTm n}
    (hi : Γ ⊢[PRAAx] lt i b) (hj : Γ ⊢[PRAAx] lt j (p+q)) :
    Γ ⊢[PRAAx] cell (matAdd (hcatMat A B b p q) (hcatMat C D b p q) b (p+q)) i j
      ≐ cell (hcatMat (matAdd A C b p) (matAdd B D b q) b p q) i j := by
  refine (matAdd_at _ _ _ _ _ _ hi hj).eqTrans ?_
  ipra_rcases lt_or_le j p as l | r with [hi,hj]
  · exact (RationalAlgebra.add_congr (hcatMat_left _ _ _ _ _ _ _ hi l)
      (hcatMat_left _ _ _ _ _ _ _ hi l)).eqTrans
      ((hcatMat_left _ _ _ _ _ _ _ hi l).eqTrans (matAdd_at _ _ _ _ _ _ hi l)).eqSymm
  have e := eq_add_of_le r
  have k : le p j :: Γ ⊢[PRAAx] lt (monus j p) q := by ipra_le! with [e,hj]
  exact (RationalAlgebra.add_congr (hcatMat_right _ _ _ _ _ _ _ hi r hj)
    (hcatMat_right _ _ _ _ _ _ _ hi r hj)).eqTrans
    ((hcatMat_right _ _ _ _ _ _ _ hi r hj).eqTrans (matAdd_at _ _ _ _ _ _ hi k)).eqSymm

theorem add_hcat (A B C D b p q : PTm n) :
    Γ ⊢[PRAAx] matEq (matAdd (hcatMat A B b p q) (hcatMat C D b p q) b (p+q))
      (hcatMat (matAdd A C b p) (matAdd B D b q) b p q) b (p+q) := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] using [subst_cell,subst_rationalEq,subst_matAdd,subst_hcatMat]
  exact rationalEq_of_eq (add_at _ _ _ _ hi hj)

theorem multiply_upper (X Y A C B b p q : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat X Y b p q) (blockUpperTri A C B p q) b (p+q) (p+q))
      (hcatMat (matMul X A b p p) (matAdd (matMul X C b p q) (matMul Y B b q q) b q) b p q)
      b (p+q) := by
  have rows := matAdd_congr_matEq (matMul_hcat_right (Γ := Γ) X A C b p p q)
    (matMul_hcat_right Y (RationalBlockTriangular.zeroMat q p) B b q p q)
  refine matEq_trans (matMul_hcat_vcat X Y _ _ b p q (p+q)) (matEq_trans rows ?_)
  refine matEq_trans (add_hcat _ _ _ _ b p q) (matEq_hcatMat ?_ (matEq_refl _ b q))
  exact matEq_trans (matAdd_congr_matEq (matEq_refl _ b p) (matMul_zero_right b q p Y))
    (matAdd_zero_right _ b p)

theorem column_shear (X Y C b p q : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (hcatMat X Y b p q)
      (blockUpperTri (identityMat p) C (identityMat q) p q) b (p+q) (p+q))
      (hcatMat X (matAdd (matMul X C b p q) Y b q) b p q) b (p+q) :=
  matEq_trans (multiply_upper X Y _ C _ b p q) (matEq_hcatMat (matMul_id_right X b p)
    (matAdd_congr_matEq (matEq_refl _ b q) (matMul_id_right Y b q)))

theorem determinant_add (H X Y C b p q : PTm n) :
    Γ ⊢[PRAAx] rationalEq
      (determinant (metricGram H (hcatMat X (matAdd (matMul X C b p q) Y b q) b p q) b (p+q)) (p+q))
      (determinant (metricGram H (hcatMat X Y b p q) b (p+q)) (p+q)) := by
  have eq := metricGram_congr_matEq (matEq_refl H b b) (column_shear (Γ := Γ) X Y C b p q)
  exact rationalEq_trans (determinant_congr_matEq _ _ _ (matEq_symm eq))
    (gram_shear H (hcatMat X Y b p q) C b p q)

#print axioms column_shear
#print axioms determinant_add

end LeanProofs.IPRA.Analysis.RationalColumnShear
