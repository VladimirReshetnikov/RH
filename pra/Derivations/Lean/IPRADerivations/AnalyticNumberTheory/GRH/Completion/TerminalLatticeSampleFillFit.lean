import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleClassFit

/-! A discrepancy of J/R per original coordinate costs at most
N K J/R in the table with N input coordinates and filling
coefficients bounded by K. -/

set_option autoImplicit false
set_option maxHeartbeats 510000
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
open GaussianScalarColumnSelection (cell_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fill_fit (F X Z c b N k J R K : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hn : Γ ⊢[PRAAx] le one N)
    (hr : Γ ⊢[PRAAx] le one R) (hf : Γ ⊢[PRAAx] filling F b N K)
    (p : Γ ⊢[PRAAx] fits true (coordinates X c N k) (coordinates Z c N k) (N*c) k J R) :
    Γ ⊢[PRAAx] fits true (filled F X c b N k) (filled F Z c b N k) (b*c) k (N*(K*J)) R := by
  unfold fits fitRow
  ipra_enter [ht,hj] with [hb,hn,hr,hf,p] using
    [subst_fits,subst_filled,subst_coordinates,subst_filling,TerminalCrossStack.subst_adjust]
  ipra_scope [t,j] sh Δ shifting [F,X,Z,c,b,N,k]
  have pos := Common.pos_of_one_le hb
  have qr := div_mod_at (x := t) pos
  have hp := Division.quo_lt_of_lt_mul pos ht
  have d := fit_product _ _ _ _ _ _ _ _ _ _ _ hr hf (fit_class _ _ _ _ _ _ _ _ hn hp p) qr.andE₂ hj
  have read (U : PTm _) := (cell_congr (.eqRefl (filled F' U c' b' N' k')) qr.andE₁ (.eqRefl j)).eqTrans
    ((stacked_row_at _ _ c' b' N' k' _ _ j hb hp qr.andE₂ hj).eqTrans
      (right_map_cell _ _ b' N' k' _ j qr.andE₂ hj))
  exact distance_congr (point_congr (read X').eqSymm) (read Z').eqSymm (.eqRefl _) (.eqRefl _) d

#print axioms fill_fit

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
