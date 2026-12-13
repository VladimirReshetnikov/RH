import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryProduct

/-! Only two values of the unnormalized conic height can occur at a fixed split prime. -/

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


def heights (q i j y : PTm n) :=
  y ≐ num 4*q*(j*j) ⋎ y ≐ num 16*(i*i)*(j*j)

theorem two_heights (hq : Γ ⊢[PRAAx] prime q) (o : Γ ⊢[PRAAx] par q ≐ one)
    (c : Γ ⊢[PRAAx] short q q i j) (hy : Γ ⊢[PRAAx] le one y)
    (h : Γ ⊢[PRAAx] normEq (q*q) x y) :
    Γ ⊢[PRAAx] norm i j ≐ q ⋏ heights q i j y := by
  have v := norm_candidate (prime_pos hq) hy h
  have e := height_identity hy h
  have t := v.andE₂.andE₂
  refine .andI (candidate_detected hq o c v) ?_
  ipra_cases (dichotomy hq o v) as [a,b] with [hq,o,c,t,e]
  · have r := (unique_prime hq c (.andI t.andE₁ (.andI t.andE₂.andE₁ a))).andE₂
    exact .orI₁ ((prime_height hq a e).eqTrans (congrMul (.eqRefl _) (congrMul r r)))
  · have r := square_ordinate hq o c t.andE₁ b
    exact .orI₂ ((square_height hq b e).eqTrans
      ((congrMul (.eqRefl _) (congrMul r r)).eqTrans (by ipra_ring)))

theorem actual_heights (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] prime q)
    (hQ : Γ ⊢[PRAAx] le one Q) (prog : Γ ⊢[PRAAx] rem q (progression Q) ≐ one)
    (h : Γ ⊢[PRAAx] isometry s e p zero q one X Y) :
    let i := abscissa q (radical q Q)
    let j := ordinate q (radical q Q)
    Γ ⊢[PRAAx] norm i j ≐ q ⋏ heights q i j (yCoord s e p q X Y) := by
  have o := DiophantineNumberTheory.FermatTwoSquares.odd_of_prime_ne_two hq
    (Order.ne_symm (Common.ne_of_lt (lt_of_lt_of_le (by ipra_le!) (le_of_lt (above_disc hq hQ prog)))))
  have z := witness s e hp hq h
  exact two_heights hq o (chart_short hq hQ prog).andE₁ z.andE₁ z.andE₂

#print axioms two_heights
#print axioms actual_heights

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
