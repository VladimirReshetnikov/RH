import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryDescent

/-! One computed norm at q decides the primitive candidate obstruction, including the square branch. -/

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


theorem candidate_detected (hq : Γ ⊢[PRAAx] prime q) (o : Γ ⊢[PRAAx] par q ≐ one)
    (c : Γ ⊢[PRAAx] short q q a b) (h : Γ ⊢[PRAAx] candidate q x y) :
    Γ ⊢[PRAAx] norm a b ≐ q := by
  have g := h.andE₂.andE₂
  ipra_cases (dichotomy hq o h) as [f,k] with [hq,o,c,g]
  · exact detect hq c (.andI g.andE₁ (.andI g.andE₂.andE₁ f))
  · exact .orE (descend hq o g.andE₁ k) (detect hq.wk c.wk Prf.hyp0) (detect hq.wk c.wk Prf.hyp0)

def measured (q Q : PTm n) := lengthSq q (radical q Q)

variable (hq : Γ ⊢[PRAAx] prime q) (hQ : Γ ⊢[PRAAx] le one Q)
  (prog : Γ ⊢[PRAAx] rem q (progression Q) ≐ one)
include hq hQ prog

theorem measured_eq (h : Γ ⊢[PRAAx] candidate q x y) :
    Γ ⊢[PRAAx] measured q Q ≐ q := by
  have o := DiophantineNumberTheory.FermatTwoSquares.odd_of_prime_ne_two hq
    (Order.ne_symm (Common.ne_of_lt (lt_of_lt_of_le (by ipra_le!) (le_of_lt (above_disc hq hQ prog)))))
  exact candidate_detected hq o (chart_short hq hQ prog).andE₁ h

theorem measured_witness (h : Γ ⊢[PRAAx] measured q Q ≐ q) :
    let t := radical q Q
    Γ ⊢[PRAAx] represents q (abscissa q t) (ordinate q t) := by
  have c := (chart_short hq hQ prog).andE₁
  exact .andI c.andE₁ (.andI c.andE₂.andE₁ h)

#print axioms candidate_detected
#print axioms measured_eq
#print axioms measured_witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
