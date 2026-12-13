import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryHalving

/-! Halving q-x and q+x gives two positive factors with sum q. -/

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


def minor (q x : PTm n) := monus (half q) (half x)
def major (q x : PTm n) := x + minor q x

theorem half_difference (o : Γ ⊢[PRAAx] par q ≐ one) (i : Γ ⊢[PRAAx] par x ≐ one)
    (h : Γ ⊢[PRAAx] norm x y ≐ q*q) : Γ ⊢[PRAAx] q ≐ x + two*minor q x := by
  have z := odd_of o
  have w := odd_of i
  unfold norm at h
  have v : Γ ⊢[PRAAx] le x q := Common.le_of_sq_le (by ipra_le! with [h])
  have a : Γ ⊢[PRAAx] le (half x) (half q) := by
    refine Common.mul_cancel_le (show Γ ⊢[PRAAx] le one two by ipra_le!) ?_
    ipra_le sl v with natEq w - natEq z
  unfold minor
  ipra_lc natEq z - natEq w + 2 * natEq (eq_add_of_le a)

theorem factors (o : Γ ⊢[PRAAx] par q ≐ one) (hy : Γ ⊢[PRAAx] le one y)
    (h : Γ ⊢[PRAAx] norm x y ≐ q*q) :
    let a := minor q x
    let b := major q x
    Γ ⊢[PRAAx] le one a ⋏ le one b ⋏ a+b ≐ q ⋏ a*b ≐ num 9239*(half y*half y) := by
  have z := order_parity o h
  have s := half_difference o z.andE₁ h
  have t := even_of z.andE₂
  have v : Γ ⊢[PRAAx] minor q x*major q x ≐ num 9239*(half y*half y) := by
    unfold norm at h
    unfold major
    refine Common.mul_cancel_eq (show Γ ⊢[PRAAx] num 4 ≐ succ (pred (num 4)) from Common.succ_pos _) ?_
    ipra_lc -natEq h - 𝔞 (q+x+two*minor q x) * natEq s + 9239 * natEq (congrMul t t)
  have b : Γ ⊢[PRAAx] le one (minor q x) := by
    ipra_cases (zero_or_succ (minor q x)) as [e,f] with [hy,h,s]
    · have r := Common.one_le_mul _ _ hy hy
      have w := s.eqTrans ((congrAdd (.eqRefl _) (congrMul (.eqRefl _) e)).eqTrans (show _ ⊢[PRAAx] _ ≐ x by ipra_ring))
      have j := h.eqTrans (congrMul w w)
      unfold norm at j
      have g : (minor q x ≐ zero) :: Γ ⊢[PRAAx] le one zero := by ipra_le! with [r,j]
      exact lt_zero_absurd _ g
    · exact Order.zero_lt_of_eq_succ f
  unfold major
  exact .andI b (.andI (by ipra_le! with [b]) (.andI (by ipra_lc -natEq s) v))

#print axioms half_difference
#print axioms factors

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
