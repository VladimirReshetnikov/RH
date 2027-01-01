import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingIntegralCoefficients
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIntegerCells
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianPowerColumn
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.QSumTactics
import IPRADerivations.Core.Chain
import IPRADerivations.Core.OffsetOrder

/-! # Applying a rectangular matrix of polynomials to a column

For each output row, store the coefficients of the input polynomials in
ascending degree order. Left multiplication by the transpose of the given
column then computes the coefficients of that output row. Associativity
identifies evaluation with application of the evaluated matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace LeanProofs.IPRA.Analysis.GaussianPolynomialMatrixColumn

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianIntegerCell (isIntCell_congr isIntCell_of_integral integral_of_isIntCell)
open GaussianIntegerCells (integerRect integerRow subst_integerRect integerRect_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianPowerColumn (powerColumn subst_powerColumn power_dot)
open GaussianRationalFiberVandermonde (table subst_table table_scalar_shape)
open GaussianRationalHorner (evaluate subst_evaluate)
open GaussianRationalLowCoefficientConvolution (exponent_inside)
open GaussianRationalMatrixFiniteSums (scalarDot scalarBody subst_scalarDot subst_scalarData
  scalar_body_at scalar_dot_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalRightMapRank (rightMap subst_rightMap right_map_cell)
open GaussianRationalRowElimination (shape)
open GaussianRationalRowIndependence (transpose subst_transpose transpose_lookup)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (evaluationBody)
open SourceCoefficientReductionIntegerReading (integral_congr integral_mul integral_sum)
open SourceCoefficientReductionIntegralCoefficients (prefixIntegral subst_prefixIntegral prefix_integral_at)
open SpreadMatrixTrace (same row assoc read)

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y v m k L i j e : PTm n}

def integralRow (Y k L i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift k) ⟶
    (length (cell (Syn.shift Y) (Syn.shift i) (var 0)) ≐ succ (Syn.shift L)) ⋏
    prefixIntegral (cell (Syn.shift Y) (Syn.shift i) (var 0)) (Syn.shift L))

def integralTable (Y m k L : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶
    integralRow (Syn.shift Y) (Syn.shift k) (Syn.shift L) (var 0))

ipra_subst integralRow [Syn.subst_shift,Syn.shift_subst,subst_length,subst_cell,subst_prefixIntegral]
ipra_subst integralTable [Syn.subst_shift,Syn.shift_subst,subst_integralRow]

theorem integralTable_at (h : Γ ⊢[PRAAx] integralTable Y m k L)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] (length (cell Y i j) ≐ succ L) ⋏ prefixIntegral (cell Y i j) L := by
  ipra_elim h at i with [hi] using [integralTable,subst_integralRow]
    at j with [hj] using [integralRow,subst_length,subst_cell,subst_prefixIntegral]

/-- Rectangular version of `GaussianScalarDeterminant.evaluatedTable`. -/
def evaluatedTable (Y m k z : PTm n) := table evaluationBody m k (pairT Y z)

ipra_subst evaluatedTable [subst_table]

theorem evaluated_lookup (Y z : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (evaluatedTable Y m k z) i j ≐ evaluate (cell Y i j) z := by
  ipra_table hi hj [evaluationBody,subst_evaluate,subst_cell]

private def rowBody : PTm 3 :=
  entry (cell (fstT (var 2)) (sndT (sndT (var 2))) (var 0)) (monus (fstT (sndT (var 2))) (var 1))

/-- Row j lists the coefficients of polynomial Yᵢⱼ, starting at degree zero. -/
def degreeRows (Y k L i : PTm n) := table rowBody k (succ L) (pairT Y (pairT L i))

ipra_subst degreeRows [subst_table]

theorem degreeRows_at (Y i : PTm n) (hj : Γ ⊢[PRAAx] lt j k) (he : Γ ⊢[PRAAx] lt e (succ L)) :
    Γ ⊢[PRAAx] cell (degreeRows Y k L i) j e ≐ entry (cell Y i j) (monus L e) := by
  ipra_table hj he [rowBody,subst_entry,subst_cell]

private def coefficientBody : PTm 3 :=
  scalarDot (transpose (fstT (sndT (var 2))) (fstT (sndT (sndT (var 2)))) one)
    (degreeRows (fstT (var 2)) (fstT (sndT (sndT (var 2)))) (sndT (sndT (sndT (var 2)))) (var 0))
    (fstT (sndT (sndT (var 2)))) zero (var 1)

def coefficients (Y v m k L : PTm n) :=
  table coefficientBody m (succ L) (pairT Y (pairT v (pairT k L)))

ipra_subst coefficients [subst_table]

theorem coefficients_shape (Y v m k L : PTm n) :
    Γ ⊢[PRAAx] shape (coefficients Y v m k L) m (succ L) :=
  table_scalar_shape _ _ _ _

theorem coefficients_at (Y v k : PTm n) (hi : Γ ⊢[PRAAx] lt i m) (he : Γ ⊢[PRAAx] lt e (succ L)) :
    Γ ⊢[PRAAx] cell (coefficients Y v m k L) i e ≐
      scalarDot (transpose v k one) (degreeRows Y k L i) k zero e := by
  ipra_table hi he [coefficientBody,subst_scalarDot,subst_transpose,subst_degreeRows]

theorem coefficients_integer (hY : Γ ⊢[PRAAx] integralTable Y m k L)
    (hv : Γ ⊢[PRAAx] integerRect v k one) :
    Γ ⊢[PRAAx] integerRect (coefficients Y v m k L) m (succ L) := by
  unfold integerRect integerRow
  ipra_enter [hi,he] with [hY,hv] using [subst_integralTable,subst_integerRect,subst_cell,subst_coefficients]
  refine isIntCell_congr (coefficients_at _ _ _ hi he).eqSymm
    (isIntCell_of_integral (scalar_dot_canonical _ _ _ _ _) ?_)
  refine integral_sum scalarBody _ _ ?_
  ipra_enter [hj] with [hY,hv,hi,he] using [subst_integralTable,subst_integerRect,
    subst_inst2,subst_scalarData,subst_transpose,subst_degreeRows]
  refine integral_congr (scalar_body_at _ _ _ _ _).eqSymm (integral_mul _ _ ?_ ?_)
  · exact integral_congr (transpose_lookup _ _ _ _ _ (le_refl one) hj).eqSymm
      (integral_of_isIntCell (integerRect_at hv hj (le_refl one)))
  · exact integral_congr ((exponent_inside _ _ _ (Order.le_of_lt_succ he)).eqTrans
      (degreeRows_at _ _ hj he).eqSymm) (prefix_integral_at _ _ _ (integralTable_at hY hi hj).andE₂ he)

theorem evaluate_entry (z : PTm n) (hY : Γ ⊢[PRAAx] integralTable Y m k L)
    (hi : Γ ⊢[PRAAx] lt i m) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] cell (evaluatedTable Y m k z) i j ≐
      cell (rightMap (degreeRows Y k L i) (powerColumn z (succ L)) k (succ L) one) j zero := by
  refine ipra_chain [evaluated_lookup _ _ hi hj,
    ← power_dot _ _ _ _ _ (integralTable_at hY hi hj).andE₁ ?_,
    ← right_map_cell _ _ _ _ _ _ _ hj (le_refl one)]
  ipra_enter [he] with [hj] using [subst_cell,subst_entry,subst_degreeRows]
  exact degreeRows_at _ _ hj he

theorem evaluate_row (v z : PTm n) (hY : Γ ⊢[PRAAx] integralTable Y m k L)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (rightMap (evaluatedTable Y m k z) v m k one) i zero ≐
      cell (rightMap (coefficients Y v m k L) (powerColumn z (succ L)) m (succ L) one) i zero := by
  have h1 : Γ ⊢[PRAAx] lt zero one := le_refl one
  have a := read (assoc (transpose v k one) (degreeRows Y k L i)
    (powerColumn z (succ L)) one k (succ L) one) h1 h1
  refine ipra_chain [right_map_cell _ _ _ _ _ _ _ hi h1,?_,
    ← right_map_cell _ _ _ _ _ _ _ h1 h1,← a,right_map_cell _ _ _ _ _ _ _ h1 h1,
    ?_,← right_map_cell _ _ _ _ _ _ _ hi h1]
  · ipra_qsum_congr [hj] with [hY,hi,h1] using [scalarDot,subst_scalarData,subst_evaluatedTable,
      subst_integralTable,subst_transpose,subst_degreeRows,subst_rightMap,subst_powerColumn]
    exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_commutative _ _,
      qmul_congr (transpose_lookup _ _ _ _ _ h1 hj).eqSymm (evaluate_entry _ hY hi hj),
      ← scalar_body_at _ _ _ _ _]
  · ipra_qsum_congr [he] with [hi,h1] using [scalarDot,subst_scalarData,subst_coefficients,
      subst_transpose,subst_degreeRows,subst_rightMap,subst_powerColumn]
    exact ipra_chain [scalar_body_at _ _ _ _ _,qmul_congr
      ((right_map_cell _ _ _ _ _ _ _ h1 he).eqTrans (coefficients_at _ _ _ hi he).eqSymm)
      (.eqRefl _),← scalar_body_at _ _ _ _ _]

theorem evaluate_column (v z : PTm n) (hY : Γ ⊢[PRAAx] integralTable Y m k L) :
    Γ ⊢[PRAAx] same (rightMap (evaluatedTable Y m k z) v m k one)
      (rightMap (coefficients Y v m k L) (powerColumn z (succ L)) m (succ L) one) m one := by
  unfold same row
  ipra_enter [hi,hj] with [hY] using [subst_integralTable,subst_cell,subst_rightMap,
    subst_evaluatedTable,subst_coefficients,subst_powerColumn]
  ipra_rw [Order.eq_zero_of_lt_one hj] using [subst_cell]
  exact evaluate_row _ _ hY hi

#print axioms subst_integralRow
#print axioms subst_integralTable
#print axioms integralTable_at
#print axioms subst_evaluatedTable
#print axioms evaluated_lookup
#print axioms subst_degreeRows
#print axioms degreeRows_at
#print axioms subst_coefficients
#print axioms coefficients_shape
#print axioms coefficients_at
#print axioms coefficients_integer
#print axioms evaluate_entry
#print axioms evaluate_row
#print axioms evaluate_column

end LeanProofs.IPRA.Analysis.GaussianPolynomialMatrixColumn
