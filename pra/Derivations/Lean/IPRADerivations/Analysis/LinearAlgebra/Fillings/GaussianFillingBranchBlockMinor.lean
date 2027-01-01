import IPRADerivations.Analysis.LinearAlgebra.Determinants.GaussianLastBlockDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingBranch

/-! # Extending both selectors across a final scalar block

A minor keeps its determinant if its height is unchanged. Extending
both its row and column selectors appends the scalar block at the
same position on both axes and contributes exactly the scalar. -/

set_option autoImplicit false
set_option maxHeartbeats 640000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis.GaussianFillingBranch

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.IntervalBranch (below of_lt of_le)
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open GaussianFinalBlock (finalBlock subst_finalBlock pivot last_row last_column interior)
open GaussianPolynomialDeterminantTerms (cell subst_cell one_mul_canonical)
open GaussianRationalHorner (qmul subst_qmul subst_qzero)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)
open GaussianRationalSyntheticDivision (qone qzero_canonical)
open GaussianRationalValueEquality (value_equal_of_code subst_valueEqual)
open GaussianScalarDeterminant (scalarDet subst_scalarDet scalar_det_congr scalar_det_canonical
  scalarCellsEqual scalarRowEqual)
open GaussianScalarDeterminantLastRowProduct (cell_congr)
open GaussianTranslatedNonconstant (recode recode_eq recode_congr)
open SpreadMatrixTrace (same row)
open TerminalFillingMinorAction (minorTable subst_minorTable minor_at selectionIn subst_selectionIn
  selection_in_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F W s m P Q h H i j : PTm n}

private theorem block_entry (blk : Γ ⊢[PRAAx] finalBlock F W s m)
    (p : Γ ⊢[PRAAx] selectionIn P h m) (q : Γ ⊢[PRAAx] selectionIn Q h m)
    (lo : Γ ⊢[PRAAx] le h H) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] cell (minorTable F (selector P h H m) (selector Q h H m) (succ m) H) i j ≐
      cell (minorTable W P Q m h) i j := by
  have ir := lt_of_lt_of_le hi lo
  have jr := lt_of_lt_of_le hj lo
  have valid := selection_in_at (selector_valid H p (le_refl _)) ir
  exact ipra_chain [minor_at _ _ _ _ _ _ _ ir jr valid,
    recode_congr (cell_congr (.eqRefl _) (selector_prefix _ _ lo hi) (selector_prefix _ _ lo hj)),
    recode_congr (interior blk (selection_in_at p hi) (selection_in_at q hj)),
    ← minor_at _ _ _ _ _ _ _ hi hj (selection_in_at p hi)]

theorem block_minor_keep (blk : Γ ⊢[PRAAx] finalBlock F W s m)
    (p : Γ ⊢[PRAAx] selectionIn P h m) (q : Γ ⊢[PRAAx] selectionIn Q h m) :
    Γ ⊢[PRAAx] scalarDet (minorTable F (selector P h h m) (selector Q h h m) (succ m) h) h ≐
      scalarDet (minorTable W P Q m h) h := by
  apply scalar_det_congr
  unfold scalarCellsEqual scalarRowEqual
  ipra_enter [hi,hj] with [blk,p,q] using [subst_finalBlock,subst_selectionIn,subst_selector,
    subst_valueEqual,subst_minorTable,subst_cell]
  exact value_equal_of_code (block_entry blk p q (le_refl _) hi hj)

theorem selected_final_block (blk : Γ ⊢[PRAAx] finalBlock F W s m)
    (p : Γ ⊢[PRAAx] selectionIn P h m) (q : Γ ⊢[PRAAx] selectionIn Q h m) :
    Γ ⊢[PRAAx] finalBlock
      (minorTable F (selector P h (succ h) m) (selector Q h (succ h) m) (succ m) (succ h))
      (minorTable W P Q m h) (recode s) h := by
  have hh := Order.lt_succ_of_le (le_refl (Γ := Γ) h)
  have last := selection_in_at (selector_valid (succ h) p (le_refl _)) hh
  refine .andI ?_ (.andI ?_ (.andI ?_ ?_))
  · exact ipra_chain [minor_at _ _ _ _ _ _ _ hh hh last,
      recode_congr (cell_congr (.eqRefl _) (selector_last _ _ hh) (selector_last _ _ hh)),
      recode_congr (pivot blk)]
  · ipra_enter [hj] with [blk,q,last,hh] using [subst_entry,subst_finalBlock,subst_selectionIn,
      subst_selector,subst_minorTable,subst_cell,subst_qzero]
    exact ipra_chain [minor_at _ _ _ _ _ _ _ hh (lt_of_lt_of_le hj (le_succ_self _)) last,
      recode_congr (cell_congr (.eqRefl _) (selector_last _ _ hh)
        (selector_prefix _ _ (le_succ_self _) hj)),
      recode_congr (last_row blk (selection_in_at q hj)),recode_eq _ qzero_canonical]
  · ipra_enter [hi] with [blk,p,hh] using [subst_finalBlock,subst_selectionIn,
      subst_selector,subst_minorTable,subst_cell,subst_qzero]
    have ir := lt_of_lt_of_le hi (le_succ_self _)
    have valid := selection_in_at (selector_valid _ p (le_refl _)) ir
    exact ipra_chain [minor_at _ _ _ _ _ _ _ ir hh valid,
      recode_congr (cell_congr (.eqRefl _) (selector_prefix _ _ (le_succ_self _) hi)
        (selector_last _ _ hh)),
      recode_congr (last_column blk (selection_in_at p hi)),recode_eq _ qzero_canonical]
  · unfold same row
    ipra_enter [hi,hj] with [blk,p,q] using [subst_finalBlock,subst_selectionIn,
      subst_selector,subst_minorTable,subst_cell]
    exact block_entry blk p q (le_succ_self _) hi hj

theorem block_minor_drop (blk : Γ ⊢[PRAAx] finalBlock F W s m)
    (p : Γ ⊢[PRAAx] selectionIn P h m) (q : Γ ⊢[PRAAx] selectionIn Q h m) :
    Γ ⊢[PRAAx] scalarDet
      (minorTable F (selector P h (succ h) m) (selector Q h (succ h) m) (succ m) (succ h)) (succ h) ≐
      qmul s (scalarDet (minorTable W P Q m h) h) :=
  (GaussianFinalBlock.determinant (selected_final_block blk p q)).eqTrans (qmul_recode_left _ _)

theorem block_minor (blk : Γ ⊢[PRAAx] finalBlock F W s m)
    (p : Γ ⊢[PRAAx] selectionIn P h m) (q : Γ ⊢[PRAAx] selectionIn Q h m)
    (lo : Γ ⊢[PRAAx] le h H) (hi : Γ ⊢[PRAAx] le H (succ h)) :
    Γ ⊢[PRAAx] scalarDet (minorTable F (selector P h H m) (selector Q h H m) (succ m) H) H ≐
      qmul (below h H s qone) (scalarDet (minorTable W P Q m h) h) := by
  ipra_cases lt_or_le h H as [drop,keep] with [blk,p,q,lo,hi]
  · ipra_rw [of_lt s qone drop,le_antisymm hi drop] using
      [subst_scalarDet,subst_minorTable,subst_selector,subst_qmul]
    exact block_minor_drop blk p q
  · ipra_rw [of_le s qone keep,le_antisymm keep lo] using
      [subst_scalarDet,subst_minorTable,subst_selector,subst_qmul]
    exact (block_minor_keep blk p q).eqTrans (one_mul_canonical _ (scalar_det_canonical _ _)).eqSymm

#print axioms block_entry
#print axioms block_minor_keep
#print axioms selected_final_block
#print axioms block_minor_drop
#print axioms block_minor

end LeanProofs.IPRA.Analysis.GaussianFillingBranch
