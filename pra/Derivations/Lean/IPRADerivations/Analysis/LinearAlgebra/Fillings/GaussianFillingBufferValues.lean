import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagSupport
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPowerCurve

/-! # Evaluating padded flag tables

A common degree bound can be larger than the computed horizon of each
diagram. Evaluate the same padded table on an arbitrary assignment or on
a power curve. Both products keep the original row count after labelling. -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPowerColumn (powerColumn subst_powerColumn)
open GaussianRationalMatrixFiniteSums (scalarDot)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)
open SpreadColumnBasis.Short (filling_table_value filling_power_dot)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same row)
open TerminalDiagramRadix (diagramDegree diagramRadix subst_diagramRadix marked_degree_eq)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (increasingFillings)
open TerminalFillingPolynomialRows (degree_le_list_horizon)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount
  fillingValid subst_fillingValid)
open TerminalFillingTraceLabelCounts (full_trace_height_sum)
open TerminalNullFrame.MinorSubst (powerVector subst_powerVector power_specialization)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d N i E M y H : PTm n} {g : PTm 2}

theorem buffer_value (w : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (labels : Γ ⊢[PRAAx] columnsLabelRange (entry (increasingPolynomials D d) i) d N)
    (size : Γ ⊢[PRAAx] le (flagDegree D d) H) :
    Γ ⊢[PRAAx] cell (samples D w d) i zero ≐ scalarDot (flagBuffer D d H)
      (monomialColumn w (diagramRadix D d) N (succ H)) (succ H) i zero := by
  have h := (full_trace_height_sum (Γ := Γ) (entry (increasingPolynomials D d) i) d).eqTrans
    (marked_degree_eq D (increasingFillings D d) d _ i hi)
  exact (samples_at D w d hd hi).eqTrans
    (filling_table_value _ w d (succ (diagramDegree D d)) N _ H i hi labels
      (le_congr h.eqSymm (.eqRefl _) (le_succ_self _))
      (le_trans (degree_le_list_horizon _ _ _ _ _ hi) size))

theorem buffer_power_value (z : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (labels : Γ ⊢[PRAAx] columnsLabelRange (entry (increasingPolynomials D d) i) d N)
    (size : Γ ⊢[PRAAx] le (flagDegree D d) H) :
    Γ ⊢[PRAAx] cell (samples D (powerVector (diagramRadix D d) z N) d) i zero ≐
      scalarDot (flagBuffer D d H) (powerColumn z (succ H)) (succ H) i zero := by
  have bound := le_trans (degree_le_list_horizon (increasingPolynomials D d) (diagramRadix D d)
    d _ i hi) size
  exact (samples_at D _ d hd hi).eqTrans
    ((power_specialization _ _ _ z _ labels).eqTrans (filling_power_dot _ _ _ _ _ z _ hi bound).eqSymm)

theorem labelled_in_buffer (w : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (size : Γ ⊢[PRAAx] le (flagDegree (labelled g D E d M y) d) H) :
    let L := labelled g D E d M y
    let r := retainedFillingCount D d
    let X := monomialColumn w (diagramRadix L d) (coordinateCount E M) (succ H)
    Γ ⊢[PRAAx] same (samples L w d) (rightMap (flagBuffer L d H) X r (succ H) one) r one := by
  dsimp only
  unfold same row
  ipra_enter [hi,hj] with [hd,c,h,size] using [subst_covers,subst_assignedDimensions,subst_fillingValid,
    subst_cell,subst_samples,subst_labelled,subst_rightMap,subst_flagBuffer,subst_monomialColumn,
    subst_coordinateCount,subst_retainedFillingCount,subst_flagDegree,subst_diagramRadix]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  refine Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqSymm
  exact buffer_value _ (labelled_valid g _ _ _ hd)
    (lt_congr (.eqRefl _) (labelled_count g _ _ _ _ _).eqSymm hi) (labelled_range hd c h hi) size

theorem labelled_power_in_buffer (z : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y)
    (size : Γ ⊢[PRAAx] le (flagDegree (labelled g D E d M y) d) H) :
    let L := labelled g D E d M y
    let r := retainedFillingCount D d
    let w := powerVector (diagramRadix L d) z (coordinateCount E M)
    Γ ⊢[PRAAx] same (samples L w d)
      (rightMap (flagBuffer L d H) (powerColumn z (succ H)) r (succ H) one) r one := by
  dsimp only
  unfold same row
  ipra_enter [hi,hj] with [hd,c,h,size] using [subst_covers,subst_assignedDimensions,subst_fillingValid,
    subst_cell,subst_samples,subst_labelled,subst_rightMap,subst_flagBuffer,subst_powerColumn,
    subst_coordinateCount,subst_retainedFillingCount,subst_flagDegree,subst_diagramRadix,subst_powerVector]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  refine Prf.eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqSymm
  exact buffer_power_value _ (labelled_valid g _ _ _ hd)
    (lt_congr (.eqRefl _) (labelled_count g _ _ _ _ _).eqSymm hi) (labelled_range hd c h hi) size

#print axioms buffer_value
#print axioms buffer_power_value
#print axioms labelled_in_buffer
#print axioms labelled_power_in_buffer

end LeanProofs.IPRA.Analysis.GaussianFillingAction
