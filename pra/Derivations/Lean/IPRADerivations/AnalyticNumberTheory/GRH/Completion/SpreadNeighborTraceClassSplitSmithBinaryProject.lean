import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitSmithBinaryReverse

/-! Read the unscaled first dual coordinate on each of the two packets. -/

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

open Denominator (first_row first_product inward primitive_back)
open GaussianRationalHorner (qmul_canonical)
open SpreadCodedLatticeGeometry (rightMap_diagSplit_left_at)

theorem back_term (X H K D : PTm n) (hk : Γ ⊢[PRAAx] le k u)
    (hi : Γ ⊢[PRAAx] lt i k) (ha : Γ ⊢[PRAAx] lt a two) (hj : Γ ⊢[PRAAx] lt j u)
    (d : Γ ⊢[PRAAx] cell (rightMap H D u u u) i j ≐ qzero) :
    let N := two*u
    Γ ⊢[PRAAx] cell (rightMap (unchart X H K u k)
      (kron omegaBlock D two two u u) N N N) i (u*a+j) ≐ qzero := by
  have v := lt_of_lt_of_le hi hk
  have e := first_row (kron X H two two u u) (kron X K two two u u) hk v
  ipra_rw [(place_left u hi).andE₁] at e using [subst_matchesRow]
  let T := kron omegaBlock D two two u u
  have r : Γ ⊢[PRAAx] matchesCol T T (u*a+j) (u*a+j) (two*u) := .allI (.impI (.eqRefl _))
  have b : Γ ⊢[PRAAx] lt i (two*u) := by ipra_le! with [v]
  have t := select_product b (flat_lt ha hj) (flat_lt lo v) (flat_lt ha hj) e r
  have g := tensor_product (kron_isKron (Γ := Γ) X H two two u u)
    (kron_isKron omegaBlock D two two u u)
  exact t.eqTrans ((isKron_read g lo v ha hj).eqTrans
    ((qmul_congr (.eqRefl _) d).eqTrans (qmul_zero_right _)))

theorem project_cell (f : Γ ⊢[PRAAx] canonicalCells X two two)
    (h : Γ ⊢[PRAAx] same Y (codedRealify G D u) (two*u) (two*u)) (hk : Γ ⊢[PRAAx] le k u)
    (hi : Γ ⊢[PRAAx] lt i k) (ha : Γ ⊢[PRAAx] lt a two) (hj : Γ ⊢[PRAAx] lt j u)
    (d : Γ ⊢[PRAAx] cell (rightMap H D u u u) i j ≐ qzero)
    (v : Γ ⊢[PRAAx] integerCells (rightMap (inward q k (two*u))
      (rightMap (unchart X H K u k) Y (two*u) (two*u) (two*u)) (two*u) (two*u) (two*u)) (two*u)) :
    Γ ⊢[PRAAx] isIntCell (qmul (cell X zero a)
      (qmul (ofGaussian oneCode q) (cell (rightMap H G u u u) i j))) := by
  let Z := unchart X H K u k
  let N := two*u
  have z := lt_of_lt_of_le hi hk
  have b : Γ ⊢[PRAAx] lt i N := by unfold N; ipra_le! with [z]
  have c := flat_lt ha hj
  have s := chain (pre Z N h) (rightMap_add_right _ _ _ _ _ _)
  have t := first_product G X H K f hk ha z hj
  ipra_rw [(place_left u hi).andE₁] at t using [subst_cell]
  have w := (read s b c).eqTrans ((matAdd_at _ _ _ _ _ _ b c).eqTrans
    (qadd_congr t (back_term X H K D hk hi ha hj d)))
  refine isIntCell_congr ?_ (integerCells_at v b c)
  refine (rightMap_diagSplit_left_at _ _ _ _ _ _ _ _ b c).eqTrans
    ((qmul_congr (splitDiagVal_lt _ _ _ _ _ hi) w).eqTrans ?_)
  ipra_gauss_eq

#print axioms back_term
#print axioms project_cell

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitSmith.Binary
