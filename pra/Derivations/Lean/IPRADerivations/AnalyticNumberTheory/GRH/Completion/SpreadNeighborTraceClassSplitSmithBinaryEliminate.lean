import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryEquations

/-! Eliminate the forward real block using both orders of the product. -/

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

open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalMatrixFiniteSums (scalar_body_at scalarData subst_scalarData)
open SpreadCodedTraceFamily (matZero_at subst_matZero)

theorem zero_left (A u : PTm n) :
    Γ ⊢[PRAAx] same (rightMap (matZero u u) A u u u) (matZero u u) u u := by
  unfold same row
  ipra_enter [hi,hj] using [subst_rightMap,subst_matZero,subst_cell]
  refine (right_map_cell _ _ _ _ _ _ _ hi hj).eqTrans (Prf.eqTrans ?_ (matZero_at _ _ _ _ hi hj).eqSymm)
  apply GaussianRationalMatrixFiniteSums.sum_zero_of_terms
  ipra_enter [hk] with [hi] using [subst_scalarData,subst_inst2,subst_matZero,subst_qzero]
  exact (scalar_body_at _ _ _ _ _).eqTrans
    ((qmul_congr (matZero_at _ _ _ _ hi hk) (.eqRefl _)).eqTrans (qmul_zero_left _))

theorem eliminate_real (h : Γ ⊢[PRAAx] inverses A B G H u)
    (f : Γ ⊢[PRAAx] canonicalCells H u u) :
    let v := rightMap (rightMap H A u u u) G u u u
    let d := rightMap (rightMap H B u u u) H u u u
    Γ ⊢[PRAAx] same (matSub v (matScale (naturalPoint (num 2310)) d u u) u u) H u u := by
  have g := chain (pre H u (equations h).andE₁) (rightMap_id_right _ _ _ f)
  have s := chain (rightMap_scale_right (Γ := Γ) (naturalPoint (num 2310)) H
    (rightMap B H u u u) u u u) (matScale_congr (.eqRefl _) (flip (assoc H B H u u u u)))
  exact chain (flip (chain (rightMap_sub_right _ _ _ _ _ _)
    (matSub_congr (flip (assoc H A G u u u u)) s))) g

theorem eliminate_imag (h : Γ ⊢[PRAAx] inverses A B G H u) :
    let a := rightMap (rightMap G B u u u) G u u u
    let b := rightMap (rightMap H A u u u) G u u u
    let c := rightMap (rightMap H B u u u) G u u u
    Γ ⊢[PRAAx] same (matAdd (matAdd a b u u) c u u) (matZero u u) u u := by
  have g := chain (post G u (equations h).andE₂) (zero_left G u)
  exact chain (flip (chain (rightMap_add_left _ _ _ _ _ _)
    (matAdd_congr (rightMap_add_left _ _ _ _ _ _) (same_refl _ _ _)))) g

#print axioms zero_left
#print axioms eliminate_real
#print axioms eliminate_imag

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
