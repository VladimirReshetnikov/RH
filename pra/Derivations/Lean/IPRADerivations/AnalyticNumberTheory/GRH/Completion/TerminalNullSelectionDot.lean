import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionCell
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSelectionColumns

/-! The lifted dot product depends only on the live row from the left
factor and the live column from the right factor. Selecting columns
therefore commutes with multiplication at the exact cell level. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis.GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthPackedMinor (width)
open HeckeColengthResidueAlgebra (product_congr)
open HeckeColengthCarryCoefficientSum (dotBody dotData subst_dotData dot_body_at)
open HeckeColengthResidueMatrixProduct (residueMatrixProductDims)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def dotCells (A B A' B' k i j i' j' : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
      (cell (Syn.shift A) (Syn.shift i) (var 0) ≐ cell (Syn.shift A') (Syn.shift i') (var 0)) ⋏
      (cell (Syn.shift B) (var 0) (Syn.shift j) ≐ cell (Syn.shift B') (var 0) (Syn.shift j')))
ipra_subst dotCells [Syn.subst_shift,Syn.shift_subst,subst_cell]

private theorem dot_cells_at (A B A' B' k i j i' j' s : PTm n)
    (same : Γ ⊢[PRAAx] dotCells A B A' B' k i j i' j')
    (hs : Γ ⊢[PRAAx] lt s k) :
    Γ ⊢[PRAAx] (cell A i s ≐ cell A' i' s) ⋏ (cell B s j ≐ cell B' s j') := by
  ipra_elim same at s with [hs] using [dotCells,subst_cell]

theorem dot_congr_cells (P C A B A' B' k i j i' j' : PTm n)
    (same : Γ ⊢[PRAAx] dotCells A B A' B' k i j i' j') :
    Γ ⊢[PRAAx] rowDot P C A B k i j ≐ rowDot P C A' B' k i' j' := by
  apply dot_exact
  unfold agrees
  ipra_enter [hl] with [same] using [width,subst_dotCells,subst_rowDot,subst_entry]
  refine (dot_at _ _ _ _ _ _ _ _ hl).eqTrans ?_
  refine .eqTrans ?_ (dot_at _ _ _ _ _ _ _ _ hl).eqSymm
  refine congrAp2 remF (sum_congr_bounded dotBody dotBody _ _ _ ?_) (.eqRefl _)
  ipra_enter [hs] with [same] using [subst_dotData,subst_dotCells]
  have cells := dot_cells_at _ _ _ _ _ _ _ _ _ _ same hs
  refine (dot_body_at _ _ _ _ _ _ _ _).eqTrans ?_
  refine .eqTrans ?_ (dot_body_at _ _ _ _ _ _ _ _).eqSymm
  exact entry_congr (product_congr _ _ _ cells.andE₁ cells.andE₂) (.eqRefl _)

theorem selection_dot (P C g U R h i a : PTm n)
    (ha : Γ ⊢[PRAAx] lt a h) :
    Γ ⊢[PRAAx] rowDot P C g U h i (entry R a) ≐ rowDot P C g (directedSelection U R h) h i a := by
  apply dot_congr_cells
  unfold dotCells
  ipra_enter [hk] with [ha] using [subst_directedSelection,subst_cell,subst_entry]
  exact .andI (.eqRefl _) (directed_selection_at _ _ _ _ _ hk ha).eqSymm

theorem selection_product_at (P C g U R h m i a : PTm n)
    (hr : Γ ⊢[PRAAx] selectorRange R h m)
    (hi : Γ ⊢[PRAAx] lt i h) (ha : Γ ⊢[PRAAx] lt a h) :
    Γ ⊢[PRAAx] cell (directedSelection (residueMatrixProductDims P C g U h h m) R h) i a ≐
      cell (residueMatrixProductDims P C g (directedSelection U R h) h h h) i a :=
  (directed_selection_at _ R h i a hi ha).eqTrans
    ((dot_dims_exact P C g U h h m i _ hi (selector_range_at R h m a hr ha)).eqTrans
      ((selection_dot P C g U R h i a ha).eqTrans
        (dot_dims_exact _ _ _ _ _ _ _ _ _ hi ha).eqSymm))

#print axioms dot_congr_cells
#print axioms selection_dot
#print axioms selection_product_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
