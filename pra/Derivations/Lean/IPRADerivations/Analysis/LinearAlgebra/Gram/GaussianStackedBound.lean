import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianColumnEnergyBound
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianStackedApproximation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixEntryBounds

/-! # An entrywise bound on one column across a stack of products

No bound on any other column is needed. All blocks use the same
rectangular rational matrix, with N entries per row bounded by K. -/

set_option autoImplicit false
set_option maxHeartbeats 880000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.GaussianColumnEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open GaussianMatrixEnergy (columnRadius subst_columnRadius)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalMatrixFiniteSums (scalarDot scalar_body_at subst_scalarData)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open GaussianRationalRightMapRank (right_map_cell)
open RationalArgmin (rationalLE)
open RationalRowSpanGaussianEmbedding (matrix matrix_lookup subst_matrix)
open RationalSignedInteger (natCode)
open TerminalGeneratorFilling (line filling filled subst_filling subst_filled)
open TerminalRowGramDiagonal (diagonalValue)
open TerminalSourceShortNorm (classRows stacked_row_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F X b c N k j K A p u : PTm n}

def blockRadius (X c N j A : PTm n) := Fm.all (lt (var 0) (Syn.shift c) ⟶
  columnRadius (entry (Syn.shift X) (var 0)) (Syn.shift N) (Syn.shift j) (Syn.shift A) one)

ipra_subst blockRadius [Syn.subst_shift,Syn.shift_subst,subst_columnRadius,subst_entry]

theorem product_entry (hf : Γ ⊢[PRAAx] filling F b N K)
    (col : Γ ⊢[PRAAx] columnRadius (entry X p) N j A one)
    (hu : Γ ⊢[PRAAx] lt u b) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] bounded (cell (classRows (matrix F b N) X b N k p) u j) (N*(K*A)) one := by
  refine bound_congr (right_map_cell _ _ b N k u j hu hj).eqSymm (.eqRefl _) (.eqRefl _) ?_
  unfold scalarDot
  ipra_specialize hf at u as row with [hu] using [filling]
  ipra_qsum_bound (K*A) one [hy] with [hu,row,col] using [subst_scalarData,subst_matrix,subst_entry,subst_columnRadius]
  ipra_scope y sh Δ shifting [F,b,N,u]
  ipra_specialize row at y as a with [hy] using [line]
  have h := bound_congr (matrix_lookup F' b' N' u' y hu hy).eqSymm (.eqRefl _) (.eqRefl _) a
  ipra_specialize col at y as v with [hy] using [columnRadius]
  exact bound_congr (scalar_body_at _ _ _ _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one h v)

theorem stacked (hf : Γ ⊢[PRAAx] filling F b N K) (hb : Γ ⊢[PRAAx] le one b)
    (hj : Γ ⊢[PRAAx] lt j k) (col : Γ ⊢[PRAAx] blockRadius X c N j A) :
    let B := N*(K*A)
    Γ ⊢[PRAAx] rationalLE (diagonalValue one (filled F X c b N k) (b*c) zero j)
      (natCode ((b*c)*(B*B))) := by
  intro B
  refine natural _ _ _ B ?_
  unfold B
  ipra_enter [ht] with [hf,hb,hj,col] using [subst_blockRadius,subst_filled,subst_filling]
  ipra_scope t sh Δ shifting [F,X,b,c,N,k,j]
  have pos := Common.pos_of_one_le hb
  have qr := div_mod_at (x := t) pos
  have hp := Division.quo_lt_of_lt_mul pos ht
  ipra_specialize col at (quo t b') as block with [hp] using [blockRadius,subst_columnRadius,subst_entry]
  have e := (GaussianScalarColumnSelection.cell_congr (.eqRefl (filled F' X' c' b' N' k'))
    qr.andE₁ (.eqRefl j')).eqTrans (stacked_row_at _ _ c' b' N' k' _ _ j' hb hp qr.andE₂ hj)
  exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) (product_entry hf block qr.andE₂ hj)

#print axioms product_entry
#print axioms stacked

end LeanProofs.IPRA.Analysis.GaussianColumnEnergy
