import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryTest

/-! Odd squares are one modulo eight, and 9239 is minus one modulo eight. -/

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


theorem consecutive (x : PTm n) : Γ ⊢[PRAAx] x*x+x ≐ two*half (x*x+x) := by
  refine even_of ?_
  ipra_cases (even_or_odd x) as [e,f]
  · have g := (congrAdd (congrMul e e) e)
    exact (congrAp1 parF (g.eqTrans (show _ ⊢[PRAAx] _ ≐ two*(two*half x*half x + half x) by
      ipra_ring))).eqTrans (par_double _)
  · have g := (congrAdd (congrMul f f) f)
    exact (congrAp1 parF (g.eqTrans (show _ ⊢[PRAAx] _ ≐ two*(two*half x*half x + num 3*half x + one) by
      ipra_ring))).eqTrans (par_double _)

theorem par_sq (x : PTm n) : Γ ⊢[PRAAx] par (x*x) ≐ par x :=
  par_eq_of_add_even ((congrAp1 parF (consecutive _)).eqTrans (par_double _))

theorem par_mul_odd (y : PTm n) (h : Γ ⊢[PRAAx] par x ≐ one) :
    Γ ⊢[PRAAx] par (x*y) ≐ par y := by
  have e : Γ ⊢[PRAAx] x*y ≐ y+two*(half x*y) := by ipra_lc 𝔞 y * natEq (odd_of h)
  exact (congrAp1 parF e).eqTrans (par_add_two _ _)

def eighth (x : PTm n) := half (half x*half x + half x)

theorem odd_square (h : Γ ⊢[PRAAx] par x ≐ one) :
    Γ ⊢[PRAAx] x*x ≐ num 8*eighth x + one := by
  unfold eighth
  refine (congrMul (odd_of h) (odd_of h)).eqTrans ?_
  ipra_lc 4 * natEq (consecutive (Γ := Γ) (half x))

theorem odd_pair (h : Γ ⊢[PRAAx] par x ≐ one) (g : Γ ⊢[PRAAx] par y ≐ one) :
    Γ ⊢[PRAAx] norm x y ≐ num 8*(eighth x + num 9239*eighth y + num 1155) := by
  unfold norm
  ipra_lc natEq (odd_square h) + 9239 * natEq (odd_square g)

#print axioms consecutive
#print axioms par_sq
#print axioms par_mul_odd
#print axioms odd_square
#print axioms odd_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
