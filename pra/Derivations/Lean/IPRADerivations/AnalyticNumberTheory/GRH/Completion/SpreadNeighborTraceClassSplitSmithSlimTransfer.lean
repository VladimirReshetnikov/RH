import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimFrame
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithSlimProjection

/-! Integral pairing on the unmodified directions applies to both
CM coefficients separately, even before clearing the target prime. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 6500

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianIntegerCells (integerCells_congr_same)
open GaussianMatrixTransport (clearMap clear_integer transport_finish)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open GaussianRationalHorner (subst_qmul subst_qadd)
open GaussianRationalMetric (subst_qsub)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint)
open SpreadCodedKroneckerDeterminant
open SpreadMatrixTrace (assoc subst_same)
open SpreadCodedMatrixAlgebra
open SpreadNeighborSplitChart
open SpreadNeighborSplitWeak (width)
open SpreadCodedLatticeGeometry (subst_diagSplit subst_splitDiagVal)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B D N X Y U V L R K H J i j a b c p k q l u x y w : PTm n}
variable {C P F G W E Z M t m d r : PTm n}
open LeanProofs.IPRA.Foundations.GapDecision (subst_zabs)
open SourceCoefficientReductionSignedScalar (subst_signed)
open RationalSupMetric (subst_numeratorOf)
open Ternary (subst_numOf)
open GaussianRationalHorner (subst_qzero)
open GaussianRationalSyntheticDivision (subst_qone)
open GaussianRationalFiberVandermonde (subst_delta)

open SpreadCodedTraceFamily (unrealify0)

open Denominator (ready_of_scaled outward imag)

theorem test_column (s e q : PTm n)
    (hk : Γ ⊢[PRAAx] le k j) (hj : Γ ⊢[PRAAx] lt j (halfRank s e)) :
    let N := width s e
    Γ ⊢[PRAAx] tail (rightMap (towerBack s e q k) (doubled (basis s e) (halfRank s e))
      N N N) k j := by
  have v := valid_tower (Γ := Γ) s e
  unfold valid compatible at v
  ipra_rcases v as ⟨_,_,_,_,h,_,_⟩
  exact frame_tail _ (integer_canonical (SpreadNeighborSplitChart.back_integer _ _)) h hk hj

theorem frame_entry (s e : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hk : Γ ⊢[PRAAx] le k j) (hj : Γ ⊢[PRAAx] lt j (halfRank s e))
    (hi : Γ ⊢[PRAAx] lt i (width s e))
    (x : Γ ⊢[PRAAx] canonicalCells X (width s e) (width s e))
    (h : Γ ⊢[PRAAx] integerCells (rightMap X (outbound s e q k) (width s e)
      (width s e) (width s e)) (width s e)) :
    let N := width s e
    Γ ⊢[PRAAx] isIntCell (cell (rightMap X (doubled (basis s e) (halfRank s e)) N N N) i j) := by
  let W := halfRank s e
  let N := width s e
  have v := integral_frame s e q (le_trans hk (le_of_lt hj))
  have t := assoc (Γ := Γ) X (towerChart s e q k) (outward q k N) N N N N
  have r := ready_of_scaled hq (integerCells_congr_same t h)
  have d := integerCells_of_isKron (kron_isKron (matId two) (basis s e) two two W W)
    (id_integer two) (basis_light (Γ := Γ) s e).andE₁
  exact frame_pair x v.andE₂.andE₂.andE₁ r v.andE₂.andE₁ d (test_column s e q hk hj)
    hi (first_lt s e hj)

theorem tail_integral (s e p : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (h : Γ ⊢[PRAAx] maps s e p zero q k X)
    (hk : Γ ⊢[PRAAx] le k j) (hi : Γ ⊢[PRAAx] lt i (halfRank s e))
    (hj : Γ ⊢[PRAAx] lt j (halfRank s e)) :
    let W := halfRank s e
    let U := clearMap (between s e p zero q k X) one (width s e)
    Γ ⊢[PRAAx] isIntCell (cell (rightMap (unrealify0 U W) (basis s e) W W W) i j) ⋏
      isIntCell (cell (rightMap (imag s e p zero q k X one) (basis s e) W W W) i j) := by
  let N := width s e
  have t := le_trans hk (le_of_lt hj)
  have a := between_first s e p zero hq t h.andE₂.andE₁
  have b := between_second s e p zero hq t h.andE₂.andE₂
  have g := cleared_real s e one (rightMap_canonical _ _ _ _ _) a b
  have r := lift_at (basis s e) g hi hj
  have y := transport_finish (clear_integer one (zero_bases s e p).andE₁)
    h.andE₁ (inverse_transition s e hq t).andE₂
  have c := matScale_canonical (Γ := Γ) (naturalPoint one) (between s e p zero q k X) N N
  exact .andI (isIntCell_congr r.andE₁ (frame_entry s e hq hk hj (first_lt s e hi) c y))
    (isIntCell_congr r.andE₂ (frame_entry s e hq hk hj (second_lt s e hi) c y))

#print axioms test_column
#print axioms frame_entry
#print axioms tail_integral

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Slim
