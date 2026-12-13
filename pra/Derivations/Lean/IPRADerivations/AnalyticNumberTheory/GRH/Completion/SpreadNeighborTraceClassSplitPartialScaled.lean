import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialClear
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialLift

/-! The partial tower chart has a two-sided inverse over the
integers localized at the conductor, with one conductor denominator. -/

set_option autoImplicit false
set_option maxHeartbeats 420000
set_option maxRecDepth 6000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Algebra.CubeRootTwo (sg)
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Totatives (sg_lt sg_le)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadCodedKroneckerDeterminant
open SpreadCodedLatticeGeometry (splitDiagVal splitDiagVal_lt splitDiagVal_mid splitDiagVal_tail subst_splitDiagVal)
open SpreadNeighborSplitWeak (fixed middle model modelRow supported subst_supported)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
open RationalArithmetic (select select_zero select_one)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarColumnSelection (cell_congr)
variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k u x y a b r m : PTm n}
variable {A B C D X Y : PTm n}

open GaussianRationalNaturalScale (naturalPoint)
open SpreadNeighborSplitWeak (width modulus tower_width gram neighbor model_precision tower_integral)
open SpreadCodedCyclotomicGramInverse
  (towerLattice towerAlpha towerBeta iterWidth iterForm iterInv iterModulus iter_spec)
open SpreadCodedTowerHenselSeed
  (self_adjoint_congr_dim self_adjoint_iter matIntegral_congr_dim matIntegral_of_integerCells
   point_naturalPoint rightMap_scale_id_congr rightMap_scale_id_of_product_diagonal)
open SpreadNeighborOrdinaryConductor (bases exponents bases_guard)
open SpreadNeighborOrdinaryBlock (block)
open GaussianRationalNaturalScale (subst_naturalPoint)
open SpreadNeighborOrdinaryBlock (lt_two_cases)
ipra_subst divideForm [subst_matScale,GaussianRationalHorner.subst_ofGaussian]

theorem scaled_back (hq : Γ ⊢[PRAAx] le one q) (hk : Γ ⊢[PRAAx] le k u)
    (hx : Γ ⊢[PRAAx] integerCells X two) (hb : Γ ⊢[PRAAx] integerCells B u) :
    Γ ⊢[PRAAx] integerCells
      (matScale (naturalPoint q) (partialBack X (divideForm B q u) u k) (two*u) (two*u)) (two*u) := by
  unfold integerCells integerRow
  ipra_enter [hi,hj] with [hq,hk,hx,hb] using [subst_partialBack,subst_matScale,subst_naturalPoint,
    subst_cell,subst_isIntCell,subst_integerCells,subst_divideForm]
  ipra_scope [v,w] sh Δ shifting [X,B,k,u,q]
  let A := expand X' two u'
  let D := kron X' (divideForm B' q' u') two two u' u'
  have a := rear_row A D k' hi
  unfold matchesRow at a
  ipra_specialize a at w as e with [hj] using [subst_cell]
  have l := index_lt hk hi
  refine isIntCell_congr ((matScale_at _ _ _ _ _ _ hi hj).eqTrans (qmul_congr (.eqRefl _) e)).eqSymm ?_
  unfold packet
  ipra_cases (lt_two_cases (unpack hk hi).andE₁) as [z,o] with [hq,hx,hb,l,hj]
  · ipra_rw [select_zero _ _ _ z] using [subst_isIntCell,subst_qmul,subst_cell]
    exact isIntCell_qmul (isIntCell_natural _)
      (integerCells_at (integerCells_of_isKron (expand_spec _ _ _) hx (id_integer _)) l hj)
  · ipra_rw [select_one _ _ _ o] using [subst_isIntCell,subst_qmul,subst_cell]
    exact clear_packet hq hx hb l hj

theorem conductor_bound (s e p : PTm n) (hk : Γ ⊢[PRAAx] le k (halfRank s e)) :
    let N := width s e
    Γ ⊢[PRAAx] integerCells (matScale (naturalPoint (residualScale s e))
      (partialInverse s e p k) N N) N := by
  have w : Γ ⊢[PRAAx] iterWidth bases (exponents towerAlpha towerBeta) (num 5) (pairT s e) ≐
      halfRank s e :=
    Common.mul_cancel_eq (Common.pos_of_one_le Common.one_le_two) (tower_width s e)
  have h := iter_spec (Γ := Γ) bases (exponents towerAlpha towerBeta) (num 5) (pairT s e)
    (bases_guard _ _)
  exact scaled_back h.andE₂.andE₁ hk (back_integer _ _) (integer_resize w h.andE₂.andE₂.andE₁)

#print axioms scaled_back
#print axioms conductor_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
