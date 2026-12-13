import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinarySpectrum

/-! The scaled conic height is at least 16(q−1)/9239. -/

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

theorem nonzero_first (hq : Γ ⊢[PRAAx] prime q) (c : Γ ⊢[PRAAx] short q q i j) :
    Γ ⊢[PRAAx] le one i := by
  ipra_cases (zero_or_succ i) as [z,v] with [hq,c]
  · have e : (i ≐ zero) :: Γ ⊢[PRAAx] two*i ≐ q*zero :=
      (congrMul (.eqRefl _) z).eqTrans (by ipra_ring)
    exact .botE _ (c.andE₂.andE₂.andE₁.impE (dvd_of_eq' (prime_eq_succ_pred hq) e))
  · exact Order.zero_lt_of_eq_succ v

theorem lower_height (hq : Γ ⊢[PRAAx] prime q) (c : Γ ⊢[PRAAx] short q q i j)
    (h : Γ ⊢[PRAAx] norm i j ≐ q ⋏ heights q i j y) :
    Γ ⊢[PRAAx] le (num 16*q) (num 9239*y + num 16) := by
  have u := nonzero_first hq c
  have v := c.andE₁
  have a := Common.one_le_mul _ _ u u
  have b := Common.one_le_mul _ _ v v
  have d := h.andE₁
  unfold norm at d
  ipra_cases h.andE₂ as [r,s] with [a,b,d]
  · have z := mul_le_mul_left q b
    ipra_le! with [z,r]
  · have w : (y ≐ num 16*(i*i)*(j*j)) :: Γ ⊢[PRAAx] le one (num 9239*(j*j)) := by ipra_le! with [b]
    ipra_le 16 * sl a * sl w with 9239 * natEq s + 16 * natEq d

#print axioms nonzero_first
#print axioms lower_height

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
