import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleFrameSizes

/-! Move the comparison through the real filling matrix.
Conjugation fixes every embedded filling coefficient, so only
one input error is charged in each term of a row product. -/

set_option autoImplicit false
set_option maxHeartbeats 490000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalConjugation (point point_congr point_mul point_embed)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open TerminalGeneratorFilling (filling line subst_line filled subst_filled subst_filling)
open TerminalReferenceGram (coordinates coordinate_at subst_coordinates)
open TerminalSourceShortNorm (classRows stacked_row_at)
open TerminalGramConjugation (at_sum body_at)
open private row_index_lt from IPRADerivations.AnalyticNumberTheory.GRH.Terminal.Source.Families.TerminalSourceShortNorm

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fit_class (X Z c N k J R p : PTm n)
    (hn : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] lt p c)
    (h : Γ ⊢[PRAAx] fits true (coordinates X c N k) (coordinates Z c N k) (N*c) k J R) :
    Γ ⊢[PRAAx] fits true (entry X p) (entry Z p) N k J R := by
  unfold fits fitRow
  ipra_enter [hi,hj] with [hn,hp,h] using [subst_fits,subst_coordinates,TerminalCrossStack.subst_adjust]
  ipra_scope [i,j] sh Δ shifting [X,Z,c,N,k,p]
  have ht := row_index_lt N' c' p' i hp hi
  have d := distance_congr (point_congr (coordinate_at X' c' N' k' _ _ ht hj))
    (coordinate_at Z' c' N' k' _ _ ht hj) (.eqRefl _) (.eqRefl _) (fit_at true h ht hj)
  have a := div_mod_unique_at (Common.pos_of_one_le hn) (.eqRefl (N'*p'+i)) hi
  unfold TerminalReferenceGram.readCell at d
  ipra_rw [a.andE₁,a.andE₂] at d
  exact d

theorem fit_product (F X Z b N k J R K r j : PTm n)
    (hd : Γ ⊢[PRAAx] le one R) (hf : Γ ⊢[PRAAx] filling F b N K)
    (h : Γ ⊢[PRAAx] fits true X Z N k J R)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] distanceBounded (point (scalarDot (RationalRowSpanGaussianEmbedding.matrix F b N) X N r j))
      (scalarDot (RationalRowSpanGaussianEmbedding.matrix F b N) Z N r j) (N*(K*J)) R := by
  ipra_specialize hf at r as a with [hr] using [filling]
  unfold scalarDot
  refine distance_congr (at_sum true _ _) (.eqRefl _) (.eqRefl _) (.eqRefl _) ?_
  ipra_qsum_dist (K*J) R [hi] with [hd,h,a,hr,hj] using
    [subst_line,subst_fits,RationalRowSpanGaussianEmbedding.subst_matrix,subst_scalarData]
  ipra_scope i sh Δ shifting [F,X,Z,b,N,r,j]
  ipra_specialize a at i as w with [hi] using [line]
  have f := matrix_lookup F' b' N' r' i hr hi
  have u := (point_congr (scalar_body_at (RationalRowSpanGaussianEmbedding.matrix F' b' N') X' r' j' i)).eqTrans
    ((point_mul _ _).eqTrans (qmul_congr ((point_congr f).eqTrans (point_embed _)) (.eqRefl _)))
  have v := (scalar_body_at (RationalRowSpanGaussianEmbedding.matrix F' b' N') Z' r' j' i).eqTrans (qmul_congr f (.eqRefl _))
  rw [body_at]
  exact distance_congr u.eqSymm v.eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left_one hd w (fit_at true h hi hj))

#print axioms fit_class
#print axioms fit_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
