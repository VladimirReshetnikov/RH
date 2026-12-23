import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalIdentityDot
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKroneckerIdentityLeft
import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialSystemRowMap
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalThetaRows

/-! # Full column rank before applying the Weyl filling

Using the same polynomial width for the identity and the given
filling makes the comparison a rational row map at every point.
It acts separately in each class. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaRows

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianFieldTactics (evaluate_canonical)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (canonical_congr)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarDot scalar_dot_congr)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianScalarColumnSelection (cell_congr)
open RationalFullRankSolver (fullColumns full_columns_id_left)
open RationalIdentityDot (identity_dot)
open RationalKroneckerProduct (matKron subst_matKron scalar_dot_id_left)
open RationalMatrixAlgebra (identityMat subst_identityMat)
open RationalPolynomialDot (value subst_value)
open RationalPolynomialMatrix (sample sample_at subst_sample)
open RationalPolynomialSystem (regular regular_of_row_map rowMap rowTests rowValues)
open RationalRowSpanGaussianEmbedding (matrix subst_matrix)
open TerminalSourceShortNorm (stacked_row_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {c p b N r k j : PTm n}

private theorem at_block (F P d G X z : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hp : Γ ⊢[PRAAx] lt p c)
    (hr : Γ ⊢[PRAAx] lt r b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] value (cell (polynomials F P d c b N k G X) (b*p+r) j) (width d) z ≐
      scalarDot (matrix F b N) (entry (classes P d c N k G X z) p) N r j :=
  (at_row F P d c b N k G X z _ j hb (by ipra_le 𝔞 b*sl hp + sl hr) hj).eqTrans
    ((stacked_row_at _ _ _ _ _ _ _ _ _ hb hp hr hj).eqTrans (right_map_cell _ _ b N k r j hr hj))

private theorem identity_sample (P d G X z : PTm n)
    (hN : Γ ⊢[PRAAx] le one N) (hp : Γ ⊢[PRAAx] lt p c)
    (hr : Γ ⊢[PRAAx] lt r N) (hj : Γ ⊢[PRAAx] lt j k) :
    let V := polynomials (identityMat N) P d c N N k G X
    Γ ⊢[PRAAx] cell (sample V (width d) (N*c) k z) (N*p+r) j ≐
      cell (entry (classes P d c N k G X z) p) r j := by
  intro V
  refine (sample_at V _ _ (by ipra_le 𝔞 N*sl hp + sl hr) hj).eqTrans
    ((at_block _ P d G X z hN hp hr hj).eqTrans (identity_dot _ _ hr ?_))
  exact canonical_congr (TerminalThetaProjection.projected P d c N k G X z p r j hp hr hj)
    (evaluate_canonical _ _)

private theorem filling_at (F P d G X z : PTm n) {i : PTm n}
    (hb : Γ ⊢[PRAAx] le one b) (hN : Γ ⊢[PRAAx] le one N)
    (hi : Γ ⊢[PRAAx] lt i (b*c)) (hj : Γ ⊢[PRAAx] lt j k) :
    let V := polynomials (identityMat N) P d c N N k G X
    let A := matKron (identityMat c) F c c b N
    Γ ⊢[PRAAx] value (cell (polynomials F P d c b N k G X) i j) (width d) z ≐
      scalarDot (matrix A (b*c) (N*c)) (sample V (width d) (N*c) k z) (N*c) i j := by
  intro V A
  have pos := Common.pos_of_one_le hb
  have qr := div_mod_at (x := i) pos
  have hp := Division.quo_lt_of_lt_mul pos hi
  refine (RationalPolynomialDot.congr (cell_congr (.eqRefl _) qr.andE₁ (.eqRefl j))).eqTrans
    ((at_block F P d G X z hb hp qr.andE₂ hj).eqTrans (Prf.eqSymm ?_))
  refine (scalar_dot_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) qr.andE₁ (.eqRefl _)).eqTrans
    (scalar_dot_id_left F _ _ _ hp qr.andE₂ ?_)
  ipra_enter [ht] with [hp,hN,hj] using [V,subst_polynomials,subst_identityMat,
    subst_sample,subst_width,subst_entry,subst_classes,subst_cell]
  exact identity_sample _ _ _ _ _ hN hp ht hj

theorem filling_row_map (F P d c b N k G X : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] rowMap (matKron (identityMat c) F c c b N)
      (polynomials (identityMat N) P d c N N k G X) (polynomials F P d c b N k G X)
      (b*c) (N*c) k (width d) := by
  unfold rowMap rowTests rowValues
  ipra_enter [hi,hj] with [hb,hN] using [subst_polynomials,subst_identityMat,subst_matKron,
    subst_sample,subst_width,subst_cell,subst_value,subst_scalarDot,subst_matrix]
  ipra_enter with [hi,hj,hb,hN] using [subst_polynomials,subst_identityMat,subst_matKron,
    subst_sample,subst_width,subst_cell,subst_value,subst_scalarDot,subst_matrix]
  exact filling_at _ _ _ _ _ _ hb hN hi hj

theorem regular_of_filling (f m F P d c b N k G X : PTm n)
    (hm : Γ ⊢[PRAAx] le one m) (hb : Γ ⊢[PRAAx] le one b)
    (hN : Γ ⊢[PRAAx] le one N) (rank : Γ ⊢[PRAAx] fullColumns F b N)
    (raw : Γ ⊢[PRAAx] regular f m (polynomials (identityMat N) P d c N N k G X) (width d) (N*c) k) :
    Γ ⊢[PRAAx] regular f m (polynomials F P d c b N k G X) (width d) (b*c) k :=
  regular_of_row_map hm (filling_row_map F P d c b N k G X hb hN) (full_columns_id_left c rank) raw

#print axioms filling_row_map
#print axioms regular_of_filling

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalThetaRows
