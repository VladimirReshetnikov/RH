import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimPacket

/-! All columns in the second packet pair integrally against a
base map after applying the first Smith basis on both packets. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim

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
open LeanProofs.IPRA.Foundations.GapDecision (zabs zabs_congr zabs_ofNat zabs_mul zabs_scale zabs_tri zabs_neg subst_zabs)
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm)
open SourceCoefficientReductionSignedScalar (signed signed_add signed_mul signed_neg signed_congr signed_zero signed_one subst_signed)
open SpreadNeighborDeterminantDivisor (signed_balance)
open RationalSupMetric (numeratorOf subst_numeratorOf)
open Ternary (numOf subst_numOf)
open GaussianRationalNaturalScale (natural_point_zero)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone qone_canonical)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_one_right)
open GaussianRationalLagrangeCardinals (delta_equal delta_unequal)
open GaussianRationalFiberVandermonde (delta subst_delta)
open Denominator (prime_pos first_place second_place)





open Denominator (ready_of_scaled outward clear_integer transport_finish)
open SpreadNeighborSplitWeak (modulus)

def baseMap (s e p q k X : PTm n) := clearMap (between s e p zero q k X) one (width s e)
def paired (s e p q k X : PTm n) :=
  let m := width s e
  rightMap (baseMap s e p q k X) (bothInput s e q) m m m

ipra_subst baseMap [subst_clearMap,subst_between,subst_width]
ipra_subst paired [subst_baseMap,subst_bothInput,subst_rightMap,subst_width]

theorem second_at (s e p : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] integerCells (rightMap (baseMap s e p q k X) (outbound s e q k)
      (width s e) (width s e) (width s e)) (width s e))
    (hi : Γ ⊢[PRAAx] lt i (width s e)) (hj : Γ ⊢[PRAAx] lt j (halfRank s e)) :
    Γ ⊢[PRAAx] isIntCell (cell (paired s e p q k X) i (halfRank s e*one+j)) := by
  let W := halfRank s e
  let N := width s e
  have v := integral_frame s e q hk
  have t := assoc (Γ := Γ) (baseMap s e p q k X) (towerChart s e q k) (outward q k N) N N N N
  have r := ready_of_scaled hq (copy_cells t a)
  have d : Γ ⊢[PRAAx] tail (rightMap (towerBack s e q k) (bothInput s e q) N N N) k (W*one+j) :=
    front_tail _ _ _ (back_frame _ _) hk hj
  exact frame_pair (matScale_canonical _ _ _ _) v.andE₂.andE₂.andE₁ r v.andE₂.andE₁
    (both_integer _ _ _) d hi (flat_lt SpreadNeighborSplitChart.hi hj)

theorem second_column (s e p : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (h : Γ ⊢[PRAAx] maps s e p zero q k X)
    (hj : Γ ⊢[PRAAx] lt j (halfRank s e)) :
    Γ ⊢[PRAAx] column (paired s e p q k X) (width s e) (halfRank s e*one+j) := by
  have a : Γ ⊢[PRAAx] integerCells (rightMap (baseMap s e p q k X) (outbound s e q k)
      (width s e) (width s e) (width s e)) (width s e) :=
    transport_finish (clear_integer one (zero_bases s e p).andE₁)
      h.andE₁ (inverse_transition s e hq hk).andE₂
  unfold column
  ipra_enter [hi] with [hq,hk,a,hj] using [subst_paired,subst_width,subst_halfRank,subst_integerCells,
    subst_rightMap,subst_outbound,subst_baseMap,
    subst_isIntCell,subst_cell]
  exact second_at _ _ _ hq hk a hi hj

#print axioms second_at
#print axioms second_column

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
