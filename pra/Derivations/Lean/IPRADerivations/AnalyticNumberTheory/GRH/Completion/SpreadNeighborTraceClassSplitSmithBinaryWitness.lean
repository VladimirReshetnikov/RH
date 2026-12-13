import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryNatural
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryNonzero
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryClear

/-! Every rank-one isometry produces a positive integral solution at the target prime. -/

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

open Slim (size subst_size)

def scaledX (s e p q X Y : PTm n) :=
  qmul (naturalPoint (q*q)) (coordinate s e (real s e q one p zero Y) (imag s e p zero q one X))

def scaledY (s e p q X Y : PTm n) :=
  qmul (naturalPoint (q*q)) (coordinate s e (imag s e q one p zero Y) (imag s e p zero q one X))

def xCoord (s e p q X Y : PTm n) :=
  size (trace (scaledX s e p q X Y) (scaledY s e p q X Y))
def yCoord (s e p q X Y : PTm n) := size (scaledY s e p q X Y)

theorem witness (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] prime q)
    (h : Γ ⊢[PRAAx] isometry s e p zero q one X Y) :
    let x := xCoord s e p q X Y
    let y := yCoord s e p q X Y
    Γ ⊢[PRAAx] lt zero y ⋏ normEq (q*q) x y := by
  have u := half_pos (Γ := Γ) s e
  have t := point s e hp (prime_pos hq) u h
  have r := nonzero s e hp hq u h
  have g := clear_coordinates s e (prime_pos hq) u h
  have v := Common.one_le_mul _ _ (prime_pos hq) (prime_pos hq)
  exact .andI (positive_y v (canonical_at (rightMap_canonical _ _ _ _ _) u u)
    (canonical_at (rightMap_canonical _ _ _ _ _) u u) t r g.andE₁ g.andE₂) (equation t g.andE₁ g.andE₂)

#print axioms witness

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
