import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryThreshold

/-! At a rank-one return either the height exceeds the linear cutoff or it realizes the exceptional minimum exactly. -/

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


variable (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] prime q)
  (hQ : Γ ⊢[PRAAx] le one Q) (prog : Γ ⊢[PRAAx] rem q (progression Q) ≐ one)
  (iso : Γ ⊢[PRAAx] isometry s e p zero q one X Y)
include hp hq hQ prog iso

theorem actual_estimate :
    let i := abscissa q (radical q Q)
    let j := ordinate q (radical q Q)
    let y := yCoord s e p q X Y
    Γ ⊢[PRAAx] le (num 16*q) (num 9239*y + num 16) ⋏ extreme q i j y := by
  have c := (chart_short hq hQ prog).andE₁
  have v := actual_heights s e hp hq hQ prog iso
  exact .andI (lower_height hq c v) (threshold hq hQ prog c v)

theorem actual_small (small : Γ ⊢[PRAAx] lt (yCoord s e p q X Y) (num 16*q)) :
    let j := ordinate q (radical q Q)
    Γ ⊢[PRAAx] q ≐ one + num 9239*(j*j) ⋏ yCoord s e p q X Y ≐ num 16*(j*j) := by
  have h := (actual_estimate s e hp hq hQ prog iso).andE₂
  ipra_cases h as [a,b] with [small]
  · exact le_lt_absurd _ a small
  · have g := b.andE₂.andE₁
    have d := b.andE₂.andE₂
    exact .andI g (Common.mul_cancel_eq (prime_eq_succ_pred disc_prime)
      (by ipra_lc natEq d + 16 * natEq g))

#print axioms actual_estimate
#print axioms actual_small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
