import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFirstColumnSolver
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCompanionMatrix
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicReadback

/-! Read the inverse element of a finite monic algebra from the
first column of the rational solution of A X = I. The action uses
the reverse order of the power basis. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.Analysis.RationalMonicRepresentation

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianPolynomialMultiplicationMatrix (slot slot_range slot_complement)
open GaussianRationalHorner (canonical_congr)
open GaussianRationalMonicReduction (singleton_lookup)
open GaussianRationalValueEquality (recode_equal_of_equal_values)
open GaussianScalarColumnSelection (cell_congr)
open GaussianScalarDeterminant (scalar_cell_at evaluated_canonical)
open GaussianTranslatedNonconstant (recode_eq)
open RationalGaussianEmbedding (embed_congr embed_canonical)
open RationalMonicScalarNorm (multiplicationMatrix embeddedMatrix embedded_matrix_matches_polynomial)
open RationalRowSpanGaussianEmbedding (matrix_lookup)
open RationalScalarRows (rows row_at)
open RationalMonicAction (action)
open RationalColumnComposition (first equal)
open RationalCompanionMatrix (unit)
open RationalSquareComposition (same sameRow lift mul)
open RationalFullRankSolver (solve)

variable {n : ℕ} {Γ : List (Fm PTm n)}

export LeanProofs.IPRA.Analysis.RationalFirstColumnSolver (body read regular subst_read subst_regular)

def inverse (A m : PTm n) := read (solve A (unit m) m) m
ipra_subst inverse

theorem read_at (T m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (rows (read T m) m) i zero ≐ cell T (slot m i) zero :=
  (entry_congr (row_at (read T m) m i hi) (.eqRefl zero)).eqTrans
    ((singleton_lookup _).eqTrans (RationalFirstColumnSolver.read_entry T m i hi))

private theorem first_at (F T m i : PTm n) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (action F (rows (read T m) m) m) i zero ≐ cell (lift T m) i zero := by
  have e := slot_complement m i hi
  have h := slot_range m i hi
  have hm := le_trans (Common.one_le_succ _) hi
  refine (cell_congr (.eqRefl _) e.eqSymm (.eqRefl zero)).eqTrans
    ((RationalMonicReadback.first_cell _ _ _ _ h).eqTrans (Prf.eqTrans ?_ (matrix_lookup T m m i zero hi hm).eqSymm))
  exact embed_congr ((read_at _ _ _ h).eqTrans (cell_congr (.eqRefl T) e (.eqRefl zero)))

theorem first_column (F T m : PTm n) :
    Γ ⊢[PRAAx] first (action F (rows (read T m) m) m) (lift T m) m := by
  unfold first equal
  ipra_enter [hi] using [RationalScalarRows.subst_rows]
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
    Γ ⊢[PRAAx] same (mul (lift A m) (lift (solve A (unit m) m) m) m) (lift (unit m) m) m :=
  RationalFirstColumnSolver.solved A (unit m) m h

#print axioms first_column
#print axioms represented
#print axioms solved

end LeanProofs.IPRA.Analysis.RationalMonicRepresentation
