import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryGrid

/-! The rectangle has area just above m and weighted squared diameter at most 493m. -/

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


theorem span_pos (m : PTm n) : Γ ⊢[PRAAx] span m ≐ succ (pred (span m)) := by
  refine Common.pos_of_one_le ?_
  unfold span
  ipra_le!

theorem span_sq (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] le (span m * span m) (num 400*m) := by
  have a := isqrt_le (Γ := Γ) m
  have b := Isqrt.le_self (Γ := Γ) m
  unfold span
  ipra_le 100 * sl a + 200 * sl b + 100 * sl hm

theorem narrow (hm : Γ ⊢[PRAAx] le one m) (h : Γ ⊢[PRAAx] le y (quo m (span m))) :
    Γ ⊢[PRAAx] le (num 100*(y*y)) m := by
  have a := Division.mul_le_of_le_quo (span_pos _) h
  have b := le_trans (mul_le_mul_right _ a) (mul_le_mul_left _ a)
  have c := le_of_lt (lt_isqrt_succ_sq (Γ := Γ) m)
  refine Common.mul_cancel_le hm ?_
  unfold span at b
  ipra_le sl b + 100 * 𝔞 y * 𝔞 y * sl c

theorem diameter (hm : Γ ⊢[PRAAx] le one m) (a : Γ ⊢[PRAAx] le x (span m))
    (b : Γ ⊢[PRAAx] le y (quo m (span m))) :
    Γ ⊢[PRAAx] le (norm x y) (num 493*m) := by
  have z := le_trans (le_trans (mul_le_mul_right _ a) (mul_le_mul_left _ a)) (span_sq hm)
  have v := narrow hm b
  unfold norm
  ipra_le sl z + 93 * sl v + 61 * 𝔞 y * 𝔞 y

#print axioms span_pos
#print axioms span_sq
#print axioms narrow
#print axioms diameter

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
