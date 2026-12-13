import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryCount

/-! Cross terms of two short norm representations are strictly below the common modulus. -/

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

open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (coprime_quotients gauss eq_of_dvd' dvd_of_eq'
  dvd_mul' dvd_sub' dvd_self' gcd_dvd' coprime_dvd_left coprime_mul gcd_comm_one eq_one_of_coprime_dvd
  pos_of_eq_mul square_of_coprime dvd_le')
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (dvd_add' dvd_trans')
open Denominator (strip_prime)

private theorem half_bound (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] le (num 9239*(x*x)) (num 577*m*(num 4*m))) :
    Γ ⊢[PRAAx] lt (two*x) m := by
  ipra_cases (lt_or_le (two*x) m) as [r,b] with [hm,h]
  · exact r
  have v := le_trans (mul_le_mul_right m b) (mul_le_mul_left _ b)
  have t := Common.one_le_mul _ _ hm hm
  have r := mul_le_mul_left (num 2308) v
  have s := le_trans v (le_refl _)
  have d : le m (two*x) :: Γ ⊢[PRAAx] le (x*x) zero := by ipra_le! with [h,r]
  have w := mul_le_mul_left (num 4) d
  exact le_lt_absurd _ (le_trans s (le_congr (by ipra_ring) (by ipra_ring) w)) t

theorem cross_small (hm : Γ ⊢[PRAAx] le one m)
    (d : Γ ⊢[PRAAx] le (norm a b) (num 577*m))
    (e : Γ ⊢[PRAAx] le (norm x y) (num 4*m)) :
    Γ ⊢[PRAAx] lt (a*y+b*x) m := by
  have t := le_trans (mul_le_mul_right _ d) (mul_le_mul_left _ e)
  unfold norm at t
  have r := half_bound (x := a*y) hm (by ipra_le! with [t])
  have s := half_bound (x := b*x) hm (by ipra_le! with [t])
  ipra_cases (lt_or_le (a*y+b*x) m) as [v,g] with [r,s]
  · exact v
  · ipra_le! with [r,s,g]

#print axioms half_bound
#print axioms cross_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
