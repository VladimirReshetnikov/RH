import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionDot
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLiftDirections

/-! Selection commutes with a change of basis on the left as an equality
of entire packed tables. It holds for all precisions and dimensions. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (subst_cell)
open LeanProofs.IPRA.Analysis.GaussianRationalFiberVandermonde (subst_table)
open HeckeColengthResidueMatrixProduct
  (residueMatrixProductDims subst_residueMatrixProductDims subst_matrixData)
open private tables_eq_of_cells from
  IPRADerivations.AnalyticNumberTheory.GRH.HeckeColength.Residue.HeckeColengthResidueOrderedMinor

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem directed_selection_product (P C g U R h m : PTm n)
    (hr : Γ ⊢[PRAAx] selectorRange R h m) :
    Γ ⊢[PRAAx] directedSelection (residueMatrixProductDims P C g U h h m) R h ≐
      residueMatrixProductDims P C g (directedSelection U R h) h h h := by
  apply tables_eq_of_cells
  ipra_enter [hi,ha] with [hr] using [subst_selectorRange,subst_table,subst_cell,
    subst_residueMatrixProductDims,subst_matrixData,subst_directedSelection]
  exact selection_product_at _ _ _ _ _ _ _ _ _ hr hi ha

theorem directed_selection_lift (p F S H g U R h m : PTm n)
    (hr : Γ ⊢[PRAAx] selectorRange R h m) :
    Γ ⊢[PRAAx] directedSelection (liftMatrix p F S H g U h h m) R h ≐
      liftMatrix p F S H g (directedSelection U R h) h h h :=
  directed_selection_product _ _ g U R h m hr

theorem directed_selection_det (p F S H g U R h m : PTm n)
    (hr : Γ ⊢[PRAAx] selectorRange R h m) :
    Γ ⊢[PRAAx] liftDet p F S H (directedSelection (liftMatrix p F S H g U h h m) R h) h ≐
      liftDet p F S H (liftMatrix p F S H g (directedSelection U R h) h h h) h := by
  ipra_rw [directed_selection_lift p F S H g U R h m hr] using [subst_liftDet]

theorem Site.selection_lift (s : Site n) (p F S H m J N h R : PTm n)
    (hr : Γ ⊢[PRAAx] selectorRange R h m) :
    Γ ⊢[PRAAx] directedSelection (s.liftRows p F S H m J N h) R h ≐
      liftMatrix p F S H (s.basisAt p F S m J N h) (directedSelection s.raw R h) h h h :=
  directed_selection_lift p F S H _ s.raw R h m hr

#print axioms directed_selection_product
#print axioms directed_selection_lift
#print axioms directed_selection_det
#print axioms Site.selection_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
