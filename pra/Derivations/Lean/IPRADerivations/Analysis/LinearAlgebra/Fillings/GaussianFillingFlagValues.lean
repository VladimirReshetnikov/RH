import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingCoefficientSpan
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingLabelValues
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingTableValue

/-! # Flag values belong to the coefficient span

Use a single monomial column for all retained rows at the chosen
assignment of the group variables. The bound on the degree comes
from the input heights and is independent of the row. -/

set_option autoImplicit false
set_option maxHeartbeats 960000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)
open SpreadColumnBasis.Short (filling_table_value)
open SpreadMassFibers (covers subst_covers)
open SpreadMatrixTrace (same row)
open TerminalDiagramRadix (diagramDegree diagramRadix subst_diagramRadix marked_degree_eq)
open TerminalFillingDiagramGrid (increasingPolynomials)
open TerminalFillingDiagramRows (increasingFillings)
open TerminalFillingPolynomialRows (degree_le_list_horizon)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount
  fillingValid subst_fillingValid)
open TerminalFillingTraceLabelCounts (full_trace_height_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d N i E M y : PTm n} {g : PTm 2}

def flagMonomials (D w d N : PTm n) :=
  monomialColumn w (diagramRadix D d) N (succ (flagDegree D d))

ipra_subst flagMonomials

theorem flag_value (w : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (labels : Γ ⊢[PRAAx] columnsLabelRange (entry (increasingPolynomials D d) i) d N) :
    let V := rightMap (flagTable D d) (flagMonomials D w d N)
      (retainedFillingCount D d) (succ (flagDegree D d)) one
    Γ ⊢[PRAAx] cell (samples D w d) i zero ≐ cell V i zero := by
  intro V
  have h := (full_trace_height_sum (Γ := Γ) (entry (increasingPolynomials D d) i) d).eqTrans
    (marked_degree_eq D (increasingFillings D d) d _ i hi)
  refine (samples_at D w d hd hi).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqSymm)
  exact filling_table_value (increasingPolynomials D d) w d (succ (diagramDegree D d)) N _ _ i hi
    labels (le_congr h.eqSymm (.eqRefl _) (le_succ_self _))
    (degree_le_list_horizon _ _ _ _ _ hi)

theorem flag_in_span (w : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] labelBounds D d M) :
    let m := retainedFillingCount D d
    Γ ⊢[PRAAx] same (samples D w d)
      (rightMap (flagTable D d) (flagMonomials D w d M) m (succ (flagDegree D d)) one) m one := by
  dsimp only [same,row]
  ipra_enter [hi,hj] with [hd,h] using [subst_fillingValid,subst_labelBounds,subst_cell,subst_samples,
    subst_rightMap,subst_flagTable,subst_flagMonomials,subst_retainedFillingCount,subst_flagDegree]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact flag_value _ hd hi (retained_range hd h hi)

theorem labelled_in_span (w : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (c : Γ ⊢[PRAAx] covers g d M y) (h : Γ ⊢[PRAAx] assignedDimensions g D E d y) :
    let L := labelled g D E d M y
    let r := retainedFillingCount L d
    let X := flagMonomials L w d (coordinateCount E M)
    Γ ⊢[PRAAx] same (samples L w d) (rightMap (flagTable L d) X r (succ (flagDegree L d)) one) r one :=
  flag_in_span w (labelled_valid g E M y hd) (labelled_bounds c h)

#print axioms flag_value
#print axioms flag_in_span
#print axioms labelled_in_span

end LeanProofs.IPRA.Analysis.GaussianFillingAction
