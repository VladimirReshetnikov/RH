import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryInstance

/-! The projected inverse takes the original second column back to the primitive frame. -/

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

open Slim (basis paired bothInput both_integer)
open SpreadCodedTraceFamily (kron_same_of_same rightMap_kron)
open Denominator (inward cancel_front transport_pull clear_integer)

variable (s e : PTm n) (hp : Γ ⊢[PRAAx] le one p) (hq : Γ ⊢[PRAAx] le one q)
  (hk : Γ ⊢[PRAAx] le k (halfRank s e)) (h : Γ ⊢[PRAAx] isometry s e p zero q k X Y)
include hq hk h

theorem inverse_integral :
    let N := width s e
    Γ ⊢[PRAAx] integerCells (rightMap (inward q k N) (rightMap (towerBack s e q k)
      (raw s e q k p zero Y) N N N) N N N) N := by
  have d := Denominator.transport_pull (inverse_transition s e hq hk).andE₂ h.andE₂.andE₁.andE₁
    (clear_integer one (zero_bases s e p).andE₂)
  exact copy_cells (flip (assoc _ _ _ _ _ _ _)) d

include hp
theorem return_frame :
    let W := halfRank s e
    let N := width s e
    let G := inverse s e (real s e q k p zero Y)
    let H := inverse s e (imag s e q k p zero Y)
    Γ ⊢[PRAAx] same (rightMap (codedRealify G H W) (paired s e p q k X) N N N)
      (kron (frameX s e q) (matId W) two two W W) N N := by
  let W := halfRank s e
  let N := width s e
  let K := dual s e
  let U := raw s e q k p zero Y
  have g := output_cm K (real_form s e _ _ hp (zero_le _) h.andE₂.andE₁)
  have d := cancel_front (reverse_raw s e hp hq hk h).andE₂ (integer_canonical (both_integer s e q))
  have t := chain (assoc (doubled K W) U (paired s e p q k X) N N N N) (pre (doubled K W) N d)
  have c : Γ ⊢[PRAAx] canonicalCells (frameX s e q) two two :=
    integer_canonical (four_integer _ _ _ _)
  exact chain (post _ _ (flip g)) (chain t (chain (lift_left _ _ _ c)
    (kron_same_of_same (same_refl _ _ _) (dual_pair s e).andE₂)))

#print axioms inverse_integral
#print axioms return_frame

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
