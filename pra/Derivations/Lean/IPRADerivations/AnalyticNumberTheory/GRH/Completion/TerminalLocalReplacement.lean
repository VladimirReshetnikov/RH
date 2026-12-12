import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianScalarColumnReplacement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalSingleRank

/-! Replace column i of a rational basis B by column j of C.
For full rank B the resulting determinant is det B times the
(i,j) coordinate computed by the rational solver for B Y = C. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalReplacement

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalMatrixFiniteSums (matrixProduct product_lookup scalarDot scalar_body_at)
open GaussianRationalRowElimination (rowDot dot_body_at)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalValueEquality (equal_values_of_recode_equal)
open GaussianScalarColumnReplacement (replaced selected unchanged)
open GaussianScalarDeterminant (scalarCellsEqual scalarRowEqual scalar_det_congr)
open GaussianTranslatedNonconstant (recode_eq recode_congr)
open RationalArithmetic (select select_zero select_one multiply)
open RationalGaussianEmbedding (embed embed_congr embed_eq_iff embed_canonical embed_multiply)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup)
open RationalScalarDeterminantGaussianEmbedding (determinant determinant_embedding)
open TerminalLocalSolver (solve equation full)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 3 :=
  let x := var 2
  let y := sndT (sndT x)
  select (eqb (var 1) (fstT y)) (cell (fstT x) (var 0) (var 1))
    (cell (fstT (sndT x)) (var 0) (sndT y))

def replace (B C m i j : PTm n) := table body m m (pairT B (pairT C (pairT i j)))

def column (Y m j : PTm n) := entry (transpose (matrix Y m m) m m) j

ipra_subst replace
ipra_subst column

theorem lookup (B C m i j a b : PTm n)
    (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] cell (replace B C m i j) a b ≐ select (eqb b i) (cell B a b) (cell C a j) := by
  refine (table_lookup body m m _ a b ha hb).eqTrans ?_
  ipra_eval [body]

theorem dot (B Y m a j : PTm n) (ha : Γ ⊢[PRAAx] lt a m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] rowDot (matrix B m m) m (column Y m j) a ≐
      cell (matrixProduct (matrix B m m) (matrix Y m m) m) a j := by
  refine Prf.eqTrans ?_ (product_lookup _ _ _ _ _ ha hj).eqSymm
  unfold rowDot scalarDot column
  ipra_qsum_congr [hk] with [hj]
  exact (dot_body_at _ _ _ _).eqTrans ((qmul_congr (.eqRefl _)
    (transpose_lookup _ _ _ _ _ hj hk)).eqTrans (scalar_body_at _ _ _ _ _).eqSymm)

theorem match_at (B C m i j a b : PTm n) (h : Γ ⊢[PRAAx] full B m)
    (hj : Γ ⊢[PRAAx] lt j m) (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] cell (matrix (replace B C m i j) m m) a b ≐
      cell (replaced (matrix B m m) (column (solve B C m) m j) m i) a b := by
  refine (matrix_lookup _ _ _ _ _ ha hb).eqTrans ((embed_congr (lookup _ _ _ _ _ _ _ ha hb)).eqTrans ?_)
  ipra_rcases eq_or_ne b i as eq | ne with *
  · refine (embed_congr (select_one _ _ _ (eqb_of_eq eq))).eqTrans
      ((equation B C m a j h ha hj).eqTrans ((dot B (solve B C m) m a j ha hj).eqSymm.eqTrans ?_))
    ipra_rw [eq]
    exact (selected _ _ _ _ _ (lt_congr eq (.eqRefl _) hb) ha).eqSymm
  · have old := matrix_lookup B m m a b ha hb
    exact (embed_congr (select_zero _ _ _ (eqb_of_ne ne))).eqTrans
      ((recode_eq _ (embed_canonical _)).eqSymm.eqTrans ((recode_congr old.eqSymm).eqTrans
        (unchanged _ _ _ _ _ _ ha hb ne).eqSymm))

theorem cramer (B C m i j : PTm n) (h : Γ ⊢[PRAAx] full B m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (determinant (replace B C m i j) m)
      (multiply (determinant B m) (cell (solve B C m) i j)) := by
  have same : Γ ⊢[PRAAx] scalarCellsEqual (matrix (replace B C m i j) m m)
      (replaced (matrix B m m) (column (solve B C m) m j) m i) m := by
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [ha,hb] with [h,hj]
    exact equal_values_of_recode_equal _ _ (recode_congr (match_at _ _ _ _ _ _ _ h hj ha hb))
  have v := (transpose_lookup (matrix (solve B C m) m m) m m j i hj hi).eqTrans
    (matrix_lookup _ _ _ _ _ hi hj)
  apply (embed_eq_iff _ _).iffMp
  refine (determinant_embedding _ _).eqTrans ((scalar_det_congr _ _ _ same).eqTrans ?_)
  refine (GaussianScalarColumnReplacement.determinant _ _ _ _ hi).eqTrans ?_
  exact (qmul_congr (determinant_embedding _ _).eqSymm
    ((recode_congr v).eqTrans (recode_eq _ (embed_canonical _)))).eqTrans (embed_multiply _ _).eqSymm

#print axioms cramer

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLocalReplacement
