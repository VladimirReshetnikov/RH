import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRank
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexedCompanion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalSolver

/-! Read the inverse element of a finite monic algebra from the
first column of the rational solution of A X = I. The action uses
the reverse order of the power basis. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_decode subst_sequence)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open GaussianRationalHorner (canonical_congr)
open GaussianRationalMatrixFiniteSums (product_lookup)
open GaussianRationalMonicReduction (singleton_lookup)
open GaussianRationalRankNullityCriterion (rank)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalValueEquality (recode_equal_of_equal_values)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (scalar_cell_at evaluated_canonical)
open GaussianTranslatedNonconstant (recode_eq)
open RationalGaussianEmbedding (embed embed_congr embed_canonical)
open RationalMonicScalarNorm (multiplicationMatrix embeddedMatrix embedded_matrix_matches_polynomial)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open TerminalCrossScalar (rows row_at)
open TerminalIndexedAction (action)
open TerminalIndexedColumn (first equal)
open TerminalIndexedCompanion (unit)
open TerminalIndexedMatrix (same sameRow lift mul)
open TerminalLocalSolver (solve full equation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def body : PTm 2 := cell (fstT (var 1)) (slot (sndT (var 1)) (var 0)) zero
def read (T m : PTm n) := sequence body m (pairT T m)
def inverse (A m : PTm n) := read (solve A (unit m) m) m
def regular (A m : PTm n) := rank (lift A m) m m ≐ m

ipra_subst read
ipra_subst inverse
ipra_subst regular

theorem read_at (T m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (rows (read T m) m) i zero ≐ cell T (slot m i) zero := by
  refine (entry_congr (row_at (read T m) m i hi) (.eqRefl zero)).eqTrans
    ((singleton_lookup _).eqTrans ((sequence_decode body (x := pairT T m) hi).eqTrans ?_))
  ipra_eval [body,slot]

private theorem first_at (F T m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (action F (rows (read T m) m) m) i zero ≐ cell (lift T m) i zero := by
  have e := slot_complement m i hi
  have h := slot_range m i hi
  have hm := le_trans (Common.one_le_succ _) hi
  refine (cell_congr (.eqRefl _) e.eqSymm (.eqRefl zero)).eqTrans
    ((TerminalIndexedReadback.first_cell _ _ _ _ h).eqTrans (Prf.eqTrans ?_ (matrix_lookup T m m i zero hi hm).eqSymm))
  exact embed_congr ((read_at _ _ _ h).eqTrans (cell_congr (.eqRefl T) e (.eqRefl zero)))

theorem first_column (F T m : PTm n) :
    Γ ⊢[PRAAx] first (action F (rows (read T m) m) m) (lift T m) m := by
  unfold first equal
  ipra_enter [hi] using [TerminalCrossScalar.subst_rows]
  exact first_at _ _ _ _ hi

private theorem match_at (F G m i j : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] cell (embeddedMatrix F G m) i j ≐ cell (action F G m) i j := by
  have h := embedded_matrix_matches_polynomial F G m (.andI hm (.andI hf hg))
  have e := scalar_cell_at _ _ m i j h hi hj
  have l := canonical_congr (matrix_lookup (multiplicationMatrix F G m) m m i j hi hj) (embed_canonical _)
  exact (recode_eq _ l).eqSymm.eqTrans ((recode_equal_of_equal_values _ _ e).eqTrans
    (recode_eq _ (evaluated_canonical _ _ _ _ _ hi hj)))

theorem represented (F G m : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] same (embeddedMatrix F G m) (action F G m) m := by
  unfold same sameRow
  ipra_enter [hi,hj] with [hm,hf,hg] using [subst_rowShape,RationalMonicScalarNorm.subst_embeddedMatrix]
  exact match_at _ _ _ _ _ hm hf hg hi hj

theorem solved (A m : PTm n) (h : Γ ⊢[PRAAx] regular A m) :
    Γ ⊢[PRAAx] same (mul (lift A m) (lift (solve A (unit m) m) m) m) (lift (unit m) m) m := by
  have t : Γ ⊢[PRAAx] full A m := GaussianRationalTransposeRank.embedded A m h
  unfold same sameRow
  ipra_enter [hi,hj] with [t] using [TerminalLocalSolver.subst_full]
  ipra_scope [i,j] sh Δ shifting [A,m]
  exact (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans ((product_lookup _ _ _ _ _ hi hj).eqSymm.eqTrans
    ((equation A' (unit m') m' i j t hi hj).eqSymm.eqTrans (matrix_lookup _ _ _ _ _ hi hj).eqSymm))

#print axioms first_column
#print axioms represented
#print axioms solved

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalInverseColumn
