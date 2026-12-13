import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryProject

/-! A zero in the inverse imaginary block improves the denominator of its real partner. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (qmul qadd qzero canonical ofGaussian subst_qmul subst_qadd)
open GaussianRationalMetric (qsub subst_qsub)
open GaussianRationalSyntheticDivision (qone qmul_congr qadd_congr qsub_congr)
open GaussianRationalNaturalScale (naturalPoint natural_point_mul natural_point_add natural_point_one subst_naturalPoint)
open ComplexLogarithmRemainder (oneCode)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (same row read chain flip pre post assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadCodedAdaptedNeighbor (integerCells_rightMap)
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (diagSplit subst_diagSplit splitDiagVal splitDiagVal_lt splitDiagVal_mid
  splitDiagVal_tail subst_splitDiagVal rightMap_diagSplit_right_at)
open SpreadCodedTowerHenselSeed (qmul_naturalPoint_ofGaussian_oneCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)
open SpreadCodedTraceFamily (codedRealify integerCells_codedRealify omegaBlock integerCells_omegaBlock
  unrealify0 unrealify1 unrealify0_canonical unrealify1_canonical unrealify1_integer
  subst_codedRealify okMul0 okMul1 matZero)
open GaussianRationalSyntheticDivision (qmul_zero_right qmul_zero_left)
variable {Q : PTm n}

open Denominator (inward primitive_back)
open GaussianRationalHorner (qmul_canonical)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at scalarData subst_scalarData)
open Slim (column column_at subst_column int_sum)

def integralRow (A u i z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift u) ⟶
    isIntCell (qmul (Syn.shift z) (cell (Syn.shift A) (Syn.shift i) (var 0))))
ipra_subst integralRow [Syn.subst_shift,Syn.shift_subst,subst_isIntCell,subst_cell,subst_qmul]

theorem row_at (h : Γ ⊢[PRAAx] integralRow A u i Z) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] isIntCell (qmul Z (cell A i j)) := by
  ipra_elim h at j with [hj] using [integralRow,subst_isIntCell,subst_cell,subst_qmul]

theorem integral_pair (h : Γ ⊢[PRAAx] integralRow A u i Z) (v : Γ ⊢[PRAAx] column B u j)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j u) :
    Γ ⊢[PRAAx] isIntCell (qmul Z (cell (rightMap A B u u u) i j)) := by
  have g := read (rightMap_scale_left (Γ := Γ) Z A B u u u) hi hj
  refine isIntCell_congr (g.eqTrans (matScale_at _ _ _ _ _ _ hi hj)) ?_
  refine isIntCell_congr (right_map_cell _ _ _ _ _ _ _ hi hj).eqSymm ?_
  apply int_sum
  ipra_enter [ht] with [h,v,hi] using [subst_integralRow,subst_column,subst_cell,subst_isIntCell,
    subst_scalarData,subst_matScale,subst_inst2]
  exact isIntCell_congr ((scalar_body_at _ _ _ _ _).eqTrans
    (qmul_congr (matScale_at _ _ _ _ _ _ hi ht) (.eqRefl _))).eqSymm
    (isIntCell_qmul (row_at h ht) (column_at v ht))

theorem project_primitive
    (h : Γ ⊢[PRAAx] same Y (codedRealify G D u) (two*u) (two*u)) (hk : Γ ⊢[PRAAx] le k u)
    (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j u)
    (d : Γ ⊢[PRAAx] cell (rightMap H D u u u) i j ≐ qzero)
    (v : Γ ⊢[PRAAx] integerCells (rightMap (inward q k (two*u))
      (rightMap (unchart (SpreadNeighborSplitChart.back x w) H K u k) Y (two*u) (two*u) (two*u))
      (two*u) (two*u) (two*u)) (two*u)) :
    Γ ⊢[PRAAx] isIntCell (qmul (ofGaussian oneCode q) (cell (rightMap H G u u u) i j)) := by
  have f := integer_canonical (Γ := Γ) (SpreadNeighborSplitChart.back_integer x w)
  exact primitive_back x w (qmul_canonical _ _)
    (project_cell f h hk hi lo hj d v) (project_cell f h hk hi SpreadNeighborSplitChart.hi hj d v)

#print axioms row_at
#print axioms integral_pair
#print axioms project_primitive

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
