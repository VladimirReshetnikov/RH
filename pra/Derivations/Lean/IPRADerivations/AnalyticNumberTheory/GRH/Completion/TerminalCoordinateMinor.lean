import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStandardBasis

/-! A supplied rational coordinate matrix Y with B Y = C gives
all replacement determinants, including when B is singular.
Only nonzero minors require a local estimate on the corresponding
coordinate. No rank or uniqueness argument is needed here. -/

set_option autoImplicit false
set_option maxHeartbeats 590000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoordinateMinor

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
open Primes (prime)
open RationalMatrixProductDeterminant (product product_cell_embedding subst_product)
open RationalPrimeValuation (nonzero value)
open TerminalIndexedMatrix (same lift read subst_same subst_lift)
open TerminalLocalMinor (test)
open TerminalLocalReplacement (replace lookup column dot subst_column subst_replace)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem match_at (B C Y m i j a b : PTm n) (h : Γ ⊢[PRAAx] same (lift C m) (lift (product B Y m) m) m)
    (hj : Γ ⊢[PRAAx] lt j m) (ha : Γ ⊢[PRAAx] lt a m) (hb : Γ ⊢[PRAAx] lt b m) :
    Γ ⊢[PRAAx] cell (matrix (replace B C m i j) m m) a b ≐
      cell (replaced (matrix B m m) (column Y m j) m i) a b := by
  refine (matrix_lookup _ _ _ _ _ ha hb).eqTrans ((embed_congr (lookup _ _ _ _ _ _ _ ha hb)).eqTrans ?_)
  ipra_rcases eq_or_ne b i as eq | ne with *
  · refine (embed_congr (select_one _ _ _ (eqb_of_eq eq))).eqTrans
      (((read h ha hj).eqTrans (product_cell_embedding B Y m a j ha hj)).eqTrans ((dot B Y m a j ha hj).eqSymm.eqTrans ?_))
    ipra_rw [eq]
    exact (selected _ _ _ _ _ (lt_congr eq (.eqRefl _) hb) ha).eqSymm
  · have old := matrix_lookup B m m a b ha hb
    exact (embed_congr (select_zero _ _ _ (eqb_of_ne ne))).eqTrans
      ((recode_eq _ (embed_canonical _)).eqSymm.eqTrans ((recode_congr old.eqSymm).eqTrans
        (unchanged _ _ _ _ _ _ ha hb ne).eqSymm))

theorem cramer (B C Y m i j : PTm n) (h : Γ ⊢[PRAAx] same (lift C m) (lift (product B Y m) m) m)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] RationalArgmin.rationalEq (determinant (replace B C m i j) m)
      (multiply (determinant B m) (cell Y i j)) := by
  have same : Γ ⊢[PRAAx] scalarCellsEqual (matrix (replace B C m i j) m m)
      (replaced (matrix B m m) (column Y m j) m i) m := by
    unfold scalarCellsEqual scalarRowEqual
    ipra_enter [ha,hb] with [h,hj] using [subst_same,subst_lift,subst_product]
    exact equal_values_of_recode_equal _ _ (recode_congr (match_at _ _ _ _ _ _ _ _ h hj ha hb))
  have v := (transpose_lookup (matrix Y m m) m m j i hj hi).eqTrans
    (matrix_lookup _ _ _ _ _ hi hj)
  apply (embed_eq_iff _ _).iffMp
  refine (determinant_embedding _ _).eqTrans ((scalar_det_congr _ _ _ same).eqTrans ?_)
  refine (GaussianScalarColumnReplacement.determinant _ _ _ _ hi).eqTrans ?_
  exact (qmul_congr (determinant_embedding _ _).eqSymm
    ((recode_congr v).eqTrans (recode_eq _ (embed_canonical _)))).eqTrans (embed_multiply _ _).eqSymm

theorem test_of_bound (p B C Y m i j : PTm n) (d : ZT n)
    (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m)
    (eq : Γ ⊢[PRAAx] same (lift C m) (lift (product B Y m) m) m)
    (bound : Γ ⊢[PRAAx] nonzero (cell Y i j) ⟶ zle d (value p (cell Y i j))) :
    Γ ⊢[PRAAx] test p B C m i j d := by
  have e := cramer B C Y m i j eq hi hj
  ipra_enter [nz] with [hp,e,bound]
  have v := TerminalIndexedFactors.values _ _ _ _ hp nz e
  ipra_zle zsl (bound.impE v.andE₂.andE₁) with ZT.toZ_eq v.andE₂.andE₂

#print axioms cramer
#print axioms test_of_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoordinateMinor
