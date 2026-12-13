import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryScalar

/-! Complete the square at discriminant minus 9239 after clearing both coordinates. -/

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

def trace (X Y : PTm n) := qadd (qadd X X) Y
ipra_subst trace [subst_qadd]

theorem clear_eq (D : PTm n) (h : Γ ⊢[PRAAx] conic a b) :
    let X := qmul D a
    let Y := qmul D b
    Γ ⊢[PRAAx] qadd (qadd (qadd (qmul X X) (qmul Y X))
      (qmul (naturalPoint (num 2310)) (qmul Y Y))) (qmul D Y) ≐ qzero := by
  unfold conic at h
  refine Prf.eqTrans ?_ ((qmul_congr (.eqRefl (qmul D D)) h).eqTrans (qmul_zero_right _))
  ipra_gauss_eq

theorem complete (h : Γ ⊢[PRAAx] qadd (qadd (qadd (qmul X X) (qmul Y X))
      (qmul (naturalPoint (num 2310)) (qmul Y Y))) (qmul D Y) ≐ qzero) :
    Γ ⊢[PRAAx] qadd (qmul (trace X Y) (trace X Y))
      (qmul (naturalPoint (num 9239)) (qmul Y Y)) ≐
      qmul (qmul (naturalPoint (num 4)) D) (qsub qzero Y) := by
  let R := qmul (qmul (naturalPoint (num 4)) D) (qsub qzero Y)
  have z := (qmul_congr (.eqRefl (naturalPoint (num 4))) h).eqTrans (qmul_zero_right _)
  have v : Γ ⊢[PRAAx] qadd qzero R ≐ R := by unfold R; ipra_gauss_eq
  refine Prf.eqTrans ?_ ((qadd_congr z (.eqRefl R)).eqTrans v)
  dsimp only [R,trace,naturalPoint]
  ipra_gauss_eq

#print axioms clear_eq
#print axioms complete

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
