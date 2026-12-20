import IPRADerivations.Core.Chain
import IPRADerivations.Core.Conjunction
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianColumnCauchySchwarz
import IPRADerivations.Analysis.LinearAlgebra.Gram.Frobenius.GaussianIntegerCellBounds
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixTransport

/-! # Bounds on entries of an isometry from a Gram factorization of the scaled inverse -/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedShellBounds

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPositiveRealArithmetic (positive positive_congr)
open GaussianRationalConjugation (point point_congr subst_point)
open GaussianRationalHorner (qzero qmul canonical subst_qzero subst_qmul)
open GaussianRationalMetric (qsub qsub_canonical)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul subst_naturalPoint)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianTranslatedNonconstant (recode_eq)
open RationalSupMetric (numeratorOf)
open GaussianIntegerCells (integerCells integerCells_at)
open SpreadCodedLatticeGeometry (recode_zero_of_positive_neg_norm)
open SpreadCodedMatrixAlgebra
  (matScale matId matScale_at matScale_congr canonicalCells canonical_at rightMap_canonical
   rightMap_scale_right subst_matId)
open SpreadMatrixTrace (same read chain flip pre post assoc reverse_product)
open SpreadNeighborTraceForm (pull)
open SpreadOrthogonalProjector (adjoint gram subst_adjoint subst_gram)
open GaussianRealPoints (point_naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export GaussianIntegerCell
  (natVal subst_natVal intCell_eq_naturalPoint_of_positive isIntCell_represents_native int_box_of_positive_sub)
export GaussianSquareReading (box_of_positive_sub_represents)

private theorem cs_scale_factor (d x y z : PTm n) :
    Γ ⊢[PRAAx]
      qsub (qmul x (qmul (naturalPoint d) y))
           (qmul (point (qmul (naturalPoint d) z)) (qmul (naturalPoint d) z)) ≐
        qmul (naturalPoint d) (qsub (qmul x y) (qmul (naturalPoint d) (qmul (point z) z))) := by
  have hd := point_naturalPoint (Γ := Γ) d
  ipra_gauss_eq with [hd]

private theorem cs_zero_factor (d x y z : PTm n) (hy : Γ ⊢[PRAAx] y ≐ qzero) :
    Γ ⊢[PRAAx]
      qsub (qmul x y) (qmul (naturalPoint d) (qmul (point z) z)) ≐
        qmul (naturalPoint d) (qsub qzero (qmul z (point z))) := by
  have hd := point_naturalPoint (Γ := Γ) d
  ipra_gauss_eq with [hd, hy]

private theorem gram_inv_pull_cross {G' A' F X d b N M : PTm n}
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N M)
    (hA'gram : Γ ⊢[PRAAx] same A' (gram F b N) N N)
    (hA'G' : Γ ⊢[PRAAx] same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    let Y := rightMap F (rightMap G' X N N M) b N M
    Γ ⊢[PRAAx] same (rightMap (adjoint F b N) Y N b M) (matScale (naturalPoint d) X N M) N M := by
  intro Y
  exact ipra_chain chain [flip (assoc (adjoint F b N) F (rightMap G' X N N M) N b N M),
    post (rightMap G' X N N M) M (flip hA'gram), GaussianMatrixTransport.cancel_scaled_front hA'G' hXcan]

private theorem gram_inv_pull_diag {G' A' F X d b N M : PTm n}
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N M)
    (hG'sa : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N)
    (hA'gram : Γ ⊢[PRAAx] same A' (gram F b N) N N)
    (hA'G' : Γ ⊢[PRAAx] same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N) :
    let Y := rightMap F (rightMap G' X N N M) b N M
    let Q := rightMap (adjoint X N M) (rightMap G' X N N M) M N M
    Γ ⊢[PRAAx] same (rightMap (adjoint Y b M) Y M b M) (matScale (naturalPoint d) Q M M) M M := by
  intro Y Q
  let GX := rightMap G' X N N M
  have hYadj : Γ ⊢[PRAAx] same (adjoint Y b M) (rightMap (adjoint GX N M) (adjoint F b N) M N b) M b :=
    reverse_product F GX b N M
  have hGXadj : Γ ⊢[PRAAx] same (adjoint GX N M) (rightMap (adjoint X N M) G' M N N) M N :=
    chain (reverse_product G' X N N M) (pre (adjoint X N M) M hG'sa)
  let T := rightMap (adjoint X N M) G' M N N
  exact ipra_chain chain [post Y M (chain hYadj (post (adjoint F b N) b hGXadj)),
    assoc T (adjoint F b N) Y M N b M, pre T M (gram_inv_pull_cross hXcan hA'gram hA'G'),
    rightMap_scale_right (naturalPoint d) T X M N M,
    matScale_congr (.eqRefl (naturalPoint d)) (assoc (adjoint X N M) G' X M N N M)]

theorem coded_form_diag_positive {G' A' F X d b N M j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N M)
    (hG'sa : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N)
    (hA'gram : Γ ⊢[PRAAx] same A' (gram F b N) N N)
    (hA'G' : Γ ⊢[PRAAx] same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hj : Γ ⊢[PRAAx] lt j M) :
    let Q := rightMap (adjoint X N M) (rightMap G' X N N M) M N M
    Γ ⊢[PRAAx] positive (cell Q j j) := by
  intro Q
  let Y := rightMap F (rightMap G' X N N M) b N M
  have hYPos := gram_diag_positive Y b M j hj
  have hScale := read (gram_inv_pull_diag hXcan hG'sa hA'gram hA'G') hj hj
  have hMul : Γ ⊢[PRAAx] cell (rightMap (adjoint Y b M) Y M b M) j j ≐ qmul (naturalPoint d) (cell Q j j) :=
    hScale.eqTrans (matScale_at (naturalPoint d) Q M M j j hj hj)
  have hQcan : Γ ⊢[PRAAx] canonical (cell Q j j) :=
    canonical_at (rightMap_canonical (adjoint X N M) (rightMap G' X N N M) M N M) hj hj
  exact positive_cancel_natural hd hQcan (positive_congr hMul hYPos)

theorem coded_shell_entry_bound {G' A' F X d b N M i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N M)
    (hG'sa : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N)
    (hA'gram : Γ ⊢[PRAAx] same A' (gram F b N) N N)
    (hA'G' : Γ ⊢[PRAAx] same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j M) :
    let Q := rightMap (adjoint X N M) (rightMap G' X N N M) M N M
    Γ ⊢[PRAAx]
      positive (qsub (qmul (cell A' i i) (cell Q j j))
        (qmul (naturalPoint d) (qmul (point (cell X i j)) (cell X i j)))) := by
  intro Q
  let Y := rightMap F (rightMap G' X N N M) b N M
  have hCS := column_cauchy_schwarz F Y b N M i j hi hj
  have hAii : Γ ⊢[PRAAx] cell (rightMap (adjoint F b N) F N b N) i i ≐ cell A' i i :=
    (read hA'gram hi hi).eqSymm
  have hYjj : Γ ⊢[PRAAx]
      cell (rightMap (adjoint Y b M) Y M b M) j j ≐ qmul (naturalPoint d) (cell Q j j) :=
    (read (gram_inv_pull_diag hXcan hG'sa hA'gram hA'G') hj hj).eqTrans
      (matScale_at (naturalPoint d) Q M M j j hj hj)
  have hXY : Γ ⊢[PRAAx]
      cell (rightMap (adjoint F b N) Y N b M) i j ≐ qmul (naturalPoint d) (cell X i j) :=
    (read (gram_inv_pull_cross hXcan hA'gram hA'G') hi hj).eqTrans
      (matScale_at (naturalPoint d) X N M i j hi hj)
  have hSub := positive_congr
    ((qsub_congr (qmul_congr hAii hYjj) (qmul_congr (point_congr hXY) hXY)).eqTrans
      (cs_scale_factor d (cell A' i i) (cell Q j j) (cell X i j))) hCS
  exact positive_cancel_natural hd (qsub_canonical _ _) hSub

theorem coded_gram_inv_definite {G' A' F X d b N M i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N M)
    (hG'sa : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N)
    (hA'gram : Γ ⊢[PRAAx] same A' (gram F b N) N N)
    (hA'G' : Γ ⊢[PRAAx] same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j M)
    (hZero : Γ ⊢[PRAAx] cell (rightMap (adjoint X N M) (rightMap G' X N N M) M N M) j j ≐ qzero) :
    Γ ⊢[PRAAx] cell X i j ≐ qzero := by
  have hBound := coded_shell_entry_bound hd hXcan hG'sa hA'gram hA'G' hi hj
  have hPos := positive_cancel_natural hd (qsub_canonical _ _)
    (positive_congr (cs_zero_factor d (cell A' i i) _ (cell X i j) hZero) hBound)
  exact (recode_eq (cell X i j) (canonical_at hXcan hi hj)).eqSymm.eqTrans
    (recode_zero_of_positive_neg_norm (cell X i j) hPos)

theorem coded_isometry_entry_bound_of_gram_inv {G' A' F X G d b N i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hG'sa : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N)
    (hA'gram : Γ ⊢[PRAAx] same A' (gram F b N) N N)
    (hA'G' : Γ ⊢[PRAAx] same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hIso : Γ ⊢[PRAAx] same (pull G' X N) G N N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx]
      positive (qsub (qmul (cell A' i i) (cell G j j))
        (qmul (naturalPoint d) (qmul (point (cell X i j)) (cell X i j)))) :=
  positive_congr (qsub_congr (qmul_congr (.eqRefl _) (read hIso hj hj)) (.eqRefl _))
    (coded_shell_entry_bound hd hXcan hG'sa hA'gram hA'G' hi hj)

theorem coded_integer_isometry_box {G' A' F X G d b N i j : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hXcan : Γ ⊢[PRAAx] canonicalCells X N N)
    (hG'sa : Γ ⊢[PRAAx] same (adjoint G' N N) G' N N)
    (hA'gram : Γ ⊢[PRAAx] same A' (gram F b N) N N)
    (hA'G' : Γ ⊢[PRAAx] same (rightMap A' G' N N N) (matScale (naturalPoint d) (matId N) N N) N N)
    (hIso : Γ ⊢[PRAAx] same (pull G' X N) G N N)
    (hIntA' : Γ ⊢[PRAAx] integerCells A' N)
    (hIntG : Γ ⊢[PRAAx] integerCells G N)
    (hIntX : Γ ⊢[PRAAx] integerCells X N)
    (hi : Γ ⊢[PRAAx] lt i N)
    (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx]
      (cell A' i i ≐ naturalPoint (natVal (cell A' i i))) ⋏
      (cell G j j ≐ naturalPoint (natVal (cell G j j))) ⋏
      le (d * (zabs (numeratorOf (fstT (cell X i j))) * zabs (numeratorOf (fstT (cell X i j)))))
        (natVal (cell A' i i) * natVal (cell G j j)) := by
  have hApos := positive_congr (read hA'gram hi hi).eqSymm (gram_diag_positive F b N i hi)
  have hAeq := intCell_eq_naturalPoint_of_positive (integerCells_at hIntA' hi hi) hApos
  have hGpos := positive_congr (read hIso hj hj) (coded_form_diag_positive hd hXcan hG'sa hA'gram hA'G' hj)
  have hGeq := intCell_eq_naturalPoint_of_positive (integerCells_at hIntG hj hj) hGpos
  have hBound := coded_isometry_entry_bound_of_gram_inv hd hXcan hG'sa hA'gram hA'G' hIso hi hj
  have hProd : Γ ⊢[PRAAx] qmul (cell A' i i) (cell G j j) ≐
      naturalPoint (natVal (cell A' i i) * natVal (cell G j j)) :=
    (qmul_congr hAeq hGeq).eqTrans (natural_point_mul _ _)
  have hBox := int_box_of_positive_sub (integerCells_at hIntX hi hj)
    (positive_congr (qsub_congr hProd (.eqRefl _)) hBound)
  exact ipra_and [hAeq, hGeq, hBox]

#print axioms coded_shell_entry_bound
#print axioms coded_gram_inv_definite
#print axioms coded_integer_isometry_box

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadCodedShellBounds
