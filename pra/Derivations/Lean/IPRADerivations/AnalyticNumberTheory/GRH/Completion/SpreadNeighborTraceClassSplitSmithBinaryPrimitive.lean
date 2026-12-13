import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryRecover
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryReturn

/-! For every modified column, the corresponding row of the inverse imaginary matrix is nonzero. -/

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

open SpreadNeighborSplitWeak (modulus)
open Slim (second_column)
open Denominator (inward subst_inward)

theorem primitive_row
    (h : Γ ⊢[PRAAx] same Y (codedRealify G D u) (two*u) (two*u)) (hk : Γ ⊢[PRAAx] le k u)
    (hi : Γ ⊢[PRAAx] lt i k) (d : Γ ⊢[PRAAx] flat (rightMap H D u u u) u i)
    (v : Γ ⊢[PRAAx] integerCells (rightMap (inward q k (two*u))
      (rightMap (unchart (SpreadNeighborSplitChart.back x w) H K u k) Y (two*u) (two*u) (two*u))
      (two*u) (two*u) (two*u)) (two*u)) :
    Γ ⊢[PRAAx] integralRow (rightMap H G u u u) u i (ofGaussian oneCode q) := by
  unfold integralRow
  ipra_enter [hj] with [h,hk,hi,d,v] using [subst_same,subst_codedRealify,subst_integerCells,subst_flat,
    subst_unchart,SpreadNeighborSplitChart.subst_back,subst_inward,subst_qmul,subst_rightMap,
    subst_cell,subst_isIntCell,GaussianRationalHorner.subst_ofGaussian,ComplexLogarithmRemainder.subst_oneCode]
  exact project_primitive h hk hi hj (flat_at d hj) v

theorem no_flat (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] prime q)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (h : Γ ⊢[PRAAx] isometry s e p zero q k X Y)
    (hi : Γ ⊢[PRAAx] lt i k)
    (d : Γ ⊢[PRAAx] flat (inverse s e (imag s e q k p zero Y)) (halfRank s e) i) :
    Γ ⊢[PRAAx] Fm.bot := by
  have c := inverse_integral s e (prime_pos hq) hk h
  have f := real_form s e _ _ hp (zero_le _) h.andE₂.andE₁
  have g := primitive_row (x := shear q (modulus s e)) (w := invRoot q (modulus s e))
    (K := (towerBases s e).K) f hk hi d c
  have u := lt_of_lt_of_le hi hk
  exact recover (shear q (modulus s e)) (invRoot q (modulus s e)) hq g d u
    (second_column s e p (prime_pos hq) hk h.andE₁ u) (return_frame s e hp (prime_pos hq) hk h)

#print axioms primitive_row
#print axioms no_flat

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
