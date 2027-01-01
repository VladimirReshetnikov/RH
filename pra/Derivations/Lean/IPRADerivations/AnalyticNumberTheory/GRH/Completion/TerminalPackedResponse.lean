import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixColumn
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPackedColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalClassPaths

/-! # Reading the response table of a coordinate program

The program receives the label, the support index and external parameters.
All labels share one table. The observation of a column is determined
before any trace estimates on its scaled entries are imposed. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.Table (cell subst_cell)
open GaussianMatrixColumn (at_row)
open GaussianPackedColumns (pack subst_pack pack_at recover)
open GaussianRationalHorner (canonical)
open SpreadCodedMatrixAlgebra (canonicalCells subst_canonicalCells canonical_at canonical_of_same)
open SpreadMatrixTrace (same subst_same read)
open TerminalGeneratorProjection (target subst_target)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D m N X a l i Y : PTm n}

theorem packed_at (f : PTm 2) (z : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i m)
    (ha : Γ ⊢[PRAAx] lt a X) (hl : Γ ⊢[PRAAx] lt l N)
    (hc : Γ ⊢[PRAAx] canonical (cell (inst2 f i (pairT a z)) l zero)) :
    Γ ⊢[PRAAx] cell (observations (pack f z D m N X) m i N X) l a ≐
      cell (inst2 f i (pairT a z)) l zero := by
  refine (observation_at _ _ _ _ _ _ _ hl ha).eqTrans ?_
  ipra_rw [pack_at f z D m ha hl] using [subst_target]
  exact (TerminalGeneratorMixed.image _ _ _ hi).eqTrans (recover f z a l hd hi hc)

theorem packed_column (f : PTm 2) (z : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i m) (ha : Γ ⊢[PRAAx] lt a X)
    (hc : Γ ⊢[PRAAx] canonicalCells (inst2 f i (pairT a z)) N one) :
    Γ ⊢[PRAAx] GaussianMatrixColumn.column (observations (pack f z D m N X) m i N X) a
      (inst2 f i (pairT a z)) N := by
  unfold GaussianMatrixColumn.column
  ipra_enter [hl] with [hd,hi,ha,hc] using
    [subst_cell,subst_observations,subst_pack,subst_canonicalCells]
  exact packed_at f _ hd hi ha hl (canonical_at hc hl (le_refl one))

theorem packed_column_of_same (f : PTm 2) (z : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hi : Γ ⊢[PRAAx] lt i m) (ha : Γ ⊢[PRAAx] lt a X)
    (h : Γ ⊢[PRAAx] same (inst2 f i (pairT a z)) Y N one)
    (hc : Γ ⊢[PRAAx] canonicalCells Y N one) :
    Γ ⊢[PRAAx] GaussianMatrixColumn.column (observations (pack f z D m N X) m i N X) a Y N := by
  have col := packed_column f z hd hi ha (canonical_of_same h hc)
  unfold GaussianMatrixColumn.column
  ipra_enter [hl] with [col,h] using [subst_cell,GaussianMatrixColumn.subst_column,subst_same]
  exact (at_row col hl).eqTrans (read h hl (le_refl one))

#print axioms packed_at
#print axioms packed_column
#print axioms packed_column_of_same

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalCoefficientColumn
