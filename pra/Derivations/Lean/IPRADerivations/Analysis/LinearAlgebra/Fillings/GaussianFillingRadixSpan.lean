import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingFlagValues
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPowerCurve
import IPRADerivations.Analysis.LinearAlgebra.Gram.GaussianProjectionCommute
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPowerColumnSpan

/-! # Changing the radix of a flag coefficient table

Every radix gives a power curve. Once the radix exceeds the number
of boxes, the monomial column reconstructs every sample. Thus fixing
the image of this table suffices to fix the image for any other radix. -/

set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.GaussianFillingAction

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPowerColumn (powerColumn subst_powerColumn fixesPowers fixes_product)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SourceCoefficientReductionPivotLayout (columnsLabelRange)
open SpreadColumnBasis.Short (filling_power_dot filling_table_value)
open SpreadMatrixTrace (same row subst_same chain pre read)
open SpreadSplit.RegularFrame (replace_columns)
open TerminalDiagramRadix (diagramDegree subst_diagramDegree marked_degree_eq)
open TerminalFillingDiagramGrid (increasingPolynomials subst_increasingPolynomials)
open TerminalFillingDiagramRows (increasingFillings)
open TerminalFillingPolynomialRows (coefficientTable subst_coefficientTable listHorizon
  subst_listHorizon degree_le_list_horizon)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount
  fillingValid subst_fillingValid)
open TerminalFillingTraceLabelCounts (full_trace_height_sum)
open TerminalNullFrame.MinorSubst (powerVector subst_powerVector power_specialization)

variable {n : ℕ} {Γ : List (Fm PTm n)} {D d b N i Q J m : PTm n}

def radixDegree (D d b : PTm n) :=
  listHorizon (increasingPolynomials D d) b d (retainedFillingCount D d)

def radixTable (D d b : PTm n) :=
  coefficientTable (increasingPolynomials D d) b d (retainedFillingCount D d) (radixDegree D d b)

ipra_subst [radixDegree,radixTable]

theorem radix_power_at (b z : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (labels : Γ ⊢[PRAAx] columnsLabelRange (entry (increasingPolynomials D d) i) d N) :
    let W := succ (radixDegree D d b)
    let V := rightMap (radixTable D d b) (powerColumn z W) (retainedFillingCount D d) W one
    Γ ⊢[PRAAx] cell V i zero ≐ cell (samples D (powerVector b z N) d) i zero := by
  have bound := degree_le_list_horizon (increasingPolynomials D d) b d _ i hi
  exact ipra_chain [right_map_cell _ _ _ _ _ _ _ hi (le_refl one),
    filling_power_dot _ _ _ _ _ z _ hi bound,← power_specialization _ _ _ z _ labels,
    ← samples_at D (powerVector b z N) d hd hi]

theorem radix_power (b z : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] labelBounds D d N) :
    let r := retainedFillingCount D d
    let W := succ (radixDegree D d b)
    Γ ⊢[PRAAx] same (rightMap (radixTable D d b) (powerColumn z W) r W one)
      (samples D (powerVector b z N) d) r one := by
  dsimp only [same,row]
  ipra_enter [hi,hj] with [hd,h] using [subst_fillingValid,subst_labelBounds,subst_cell,subst_samples,
    subst_powerVector,subst_powerColumn,subst_rightMap,subst_retainedFillingCount,
    subst_radixTable,subst_radixDegree]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact radix_power_at _ _ hd hi (retained_range hd h hi)

theorem radix_value (w : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (hi : Γ ⊢[PRAAx] lt i (retainedFillingCount D d))
    (labels : Γ ⊢[PRAAx] columnsLabelRange (entry (increasingPolynomials D d) i) d N)
    (size : Γ ⊢[PRAAx] lt (diagramDegree D d) b) :
    let W := succ (radixDegree D d b)
    let V := rightMap (radixTable D d b) (monomialColumn w b N W) (retainedFillingCount D d) W one
    Γ ⊢[PRAAx] cell (samples D w d) i zero ≐ cell V i zero := by
  dsimp only
  have e := Common.pos_of_one_le (le_trans (Common.one_le_succ _) size)
  have a := Order.le_of_lt_succ (lt_congr (.eqRefl _) e size)
  have t := (full_trace_height_sum (Γ := Γ) (entry (increasingPolynomials D d) i) d).eqTrans
    (marked_degree_eq D (increasingFillings D d) d _ i hi)
  ipra_rw [e] using [subst_cell,subst_rightMap,subst_radixTable,subst_monomialColumn,subst_radixDegree]
  refine (samples_at D w d hd hi).eqTrans (Prf.eqTrans ?_
    (right_map_cell _ _ _ _ _ _ _ hi (le_refl one)).eqSymm)
  exact filling_table_value (increasingPolynomials D d) w d (pred b) N _ _ i hi labels
    (le_congr t.eqSymm (.eqRefl _) a) (degree_le_list_horizon _ _ _ _ _ hi)

theorem radix_span (w : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] labelBounds D d N) (size : Γ ⊢[PRAAx] lt (diagramDegree D d) b) :
    let r := retainedFillingCount D d
    let W := succ (radixDegree D d b)
    Γ ⊢[PRAAx] same (samples D w d)
      (rightMap (radixTable D d b) (monomialColumn w b N W) r W one) r one := by
  dsimp only [same,row]
  ipra_enter [hi,hj] with [hd,h,size] using [subst_fillingValid,subst_labelBounds,subst_cell,
    subst_samples,subst_rightMap,subst_retainedFillingCount,subst_radixTable,subst_monomialColumn,
    subst_radixDegree,subst_diagramDegree]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact radix_value _ hd hi (retained_range hd h hi) size

theorem radix_transfer_power (t z : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] labelBounds D d N) (size : Γ ⊢[PRAAx] lt (diagramDegree D d) b)
    (fix : Γ ⊢[PRAAx] same (rightMap Q (rightMap J (radixTable D d b) m (retainedFillingCount D d)
      (succ (radixDegree D d b))) m m (succ (radixDegree D d b)))
      (rightMap J (radixTable D d b) m (retainedFillingCount D d) (succ (radixDegree D d b)))
      m (succ (radixDegree D d b))) :
    let r := retainedFillingCount D d
    let W := succ (radixDegree D d t)
    let V := rightMap J (rightMap (radixTable D d t) (powerColumn z W) r W one) m r one
    Γ ⊢[PRAAx] same (rightMap Q V m m one) V m one := by
  have e := pre J m (chain (radix_power t z hd h) (radix_span _ hd h size))
  exact replace_columns _ _ _ _ _ e (GaussianProjectionCommute.extend _ one fix)

theorem radix_transfer (t : PTm n) (hd : Γ ⊢[PRAAx] fillingValid D d)
    (h : Γ ⊢[PRAAx] labelBounds D d N) (size : Γ ⊢[PRAAx] lt (diagramDegree D d) b)
    (fix : Γ ⊢[PRAAx] same (rightMap Q (rightMap J (radixTable D d b) m (retainedFillingCount D d)
      (succ (radixDegree D d b))) m m (succ (radixDegree D d b)))
      (rightMap J (radixTable D d b) m (retainedFillingCount D d) (succ (radixDegree D d b)))
      m (succ (radixDegree D d b))) :
    let W := succ (radixDegree D d t)
    let V := rightMap J (radixTable D d t) m (retainedFillingCount D d) W
    Γ ⊢[PRAAx] same (rightMap Q V m m W) V m W := by
  dsimp only
  apply fixes_product
  unfold fixesPowers same row
  ipra_enter [hi,hj] with [hd,h,size,fix] using [subst_fillingValid,subst_labelBounds,subst_cell,
    subst_rightMap,subst_retainedFillingCount,subst_radixTable,subst_powerColumn,subst_radixDegree,
    subst_diagramDegree,subst_same]
  exact read (radix_transfer_power _ _ hd h size fix) hi hj

#print axioms subst_radixDegree
#print axioms subst_radixTable
#print axioms radix_power_at
#print axioms radix_power
#print axioms radix_value
#print axioms radix_span
#print axioms radix_transfer_power
#print axioms radix_transfer

end LeanProofs.IPRA.Analysis.GaussianFillingAction
