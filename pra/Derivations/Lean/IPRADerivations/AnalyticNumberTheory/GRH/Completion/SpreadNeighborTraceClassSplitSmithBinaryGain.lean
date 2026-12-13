import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryDecision

/-! A single scalar inequality gives the second class and improves the normalized mass. -/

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


variable (s e : PTm n) (hq : Γ ⊢[PRAAx] prime q) (hQ : Γ ⊢[PRAAx] le one Q)
  (prog : Γ ⊢[PRAAx] rem q (progression Q) ≐ one)
  (ne : Γ ⊢[PRAAx] neg (measured q Q ≐ q))
include hq hQ prog

theorem represented_of_related (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] related s e p zero q one) :
    let t := radical q Q
    Γ ⊢[PRAAx] represents q (abscissa q t) (ordinate q t) := by
  have g := iso_sound s e hp (zero_le _) hq (half_pos _ _) (i := zero) h
  exact measured_witness hq hQ prog (measured_eq hq hQ prog (necessary s e (prime_pos hp) hq g))

include ne

theorem measured_gap (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] neg (related s e p zero q one) :=
  .impI (ne.wk.impE (represented_of_related s e hq.wk hQ.wk prog.wk hp.wk Prf.hyp0).andE₂.andE₂)

theorem measured_count : Γ ⊢[PRAAx] le two (classCount s e q) :=
  Denominator.two_classes_of_nonrelation s e hq (zero_le _) (half_pos _ _) (measured_gap s e hq hQ prog ne hq)

theorem measured_mass :
    Γ ⊢[PRAAx] le ((two + pred (Ternary.size (halfRank s e))) * common s e q)
      (mass s e q * Ternary.pairSize s e) := by
  have v : Γ ⊢[PRAAx] lt (num 3) q := by ipra_le! with [above_disc hq hQ prog]
  exact le_trans (mul_le_mul_right _ (add_le_add_right _ (measured_count s e hq hQ prog ne)))
    (Ternary.cm_mass s e hq (Order.ne_symm (Common.ne_of_lt v)))

#print axioms represented_of_related
#print axioms measured_gap
#print axioms measured_count
#print axioms measured_mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
