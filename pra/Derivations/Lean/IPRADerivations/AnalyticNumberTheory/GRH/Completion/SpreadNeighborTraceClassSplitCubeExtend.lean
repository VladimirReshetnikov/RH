import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeUnit

/-! Extending any finite modular inverse by the identity preserves every digit.
The same extension preserves the other tensor factor in Gram pullbacks. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalNaturalScale (naturalPoint subst_naturalPoint natural_point_zero natural_point_one
  natural_point_add natural_point_mul)
open GaussianRationalRightMapRank (rightMap right_map_cell subst_rightMap)
open SpreadNeighborSplitWeak (liftTable lift_at natural_chart subst_liftTable)
open SpreadNeighborTraceForm (pull subst_pull)
open SpreadCodedPAdicIntegrality
open SpreadCodedMatrixAlgebra
open SpreadNeighborOrdinaryBlock (block block00 block01 block10 block11 lt_two_cases)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q i j k x y : PTm n}

open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open SpreadCodedKroneckerDeterminant
open SpreadCodedTowerHenselSeed (rightMap_same_matrixProduct)
open SpreadOrthogonalProjector (adjoint adjoint_at subst_adjoint)
open SpreadMatrixTrace (same read chain pre post flip subst_same)
variable {A B C D X Y m u : PTm n}

open GaussianRationalMetric (qsub)
open GaussianRationalSyntheticDivision (qsub_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open SpreadCodedSplitNeighborDeterminant (coded_isometry_refl)

private theorem distribute (x y z : PTm n) :
    Γ ⊢[PRAAx] qsub (qmul x z) (qmul y z) ≐ qmul (qsub x y) z := by
  ipra_gauss_eq

theorem tensor_difference (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] isKron X A B m m u u) (g : Γ ⊢[PRAAx] isKron Y C B m m u u)
    (d : Γ ⊢[PRAAx] matDivisible p k (matSub A C m m) m m)
    (b : Γ ⊢[PRAAx] matIntegral p B u u) :
    Γ ⊢[PRAAx] matDivisible p k (matSub X Y (m*u) (m*u)) (m*u) (m*u) := by
  unfold matDivisible matDivisibleRow
  ipra_enter [hi,hj] with [hp,h,g,d,b]
    using [subst_prime,subst_isKron,subst_matDivisible,subst_matIntegral,subst_matSub]
  have r := flat_sides hi
  have s := flat_sides hj
  have val := qDivisible_congr _ _ (matSub_at _ _ _ _ _ _ r.andE₁ s.andE₁)
    (matDivisible_at d r.andE₁ s.andE₁)
  have eq := (matSub_at _ _ _ _ _ _ hi hj).eqTrans
    ((qsub_congr (isKron_at h hi hj) (isKron_at g hi hj)).eqTrans (distribute _ _ _))
  exact qDivisible_congr _ _ eq.eqSymm (qDivisible_congr_exp _ _ (add_zero _)
    (qDivisible_qmul hp val (matDivisible_at b r.andE₂ s.andE₂)))

def expand (A m u : PTm n) := kron A (matId u) m m u u
ipra_subst expand [subst_kron,subst_matId]

theorem expand_spec (A m u : PTm n) :
    Γ ⊢[PRAAx] isKron (expand A m u) A (matId u) m m u u :=
  kron_isKron _ _ _ _ _ _

theorem expand_inverse (u : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (inv : Γ ⊢[PRAAx] matDivisible p k (matSub (rightMap A C m m m) (matId m) m m) m m) :
    let N := m*u
    Γ ⊢[PRAAx] matDivisible p k
      (matSub (rightMap (expand A m u) (expand C m u) N N N) (matId N) N N) N N := by
  have h := tensor_product (expand_spec A m u (Γ := Γ)) (expand_spec C m u)
  exact tensor_difference hp (tensor_congr h (same_refl _ _ _) (same_refl _ _ _)
    (flip (rightMap_id_left _ _ _ (matId_canonical u))))
    (tensor_id _ _) inv (matIntegral_matId p u hp)

theorem expand_pull (C : PTm n) (h : Γ ⊢[PRAAx] isKron X A B m m u u)
    (hb : Γ ⊢[PRAAx] canonicalCells B u u) :
    Γ ⊢[PRAAx] isKron (pull X (expand C m u) (m*u)) (pull A C m) B m m u u :=
  tensor_congr (tensor_pull h (expand_spec C _ _)) (same_refl _ _ _) (same_refl _ _ _)
    (flip (coded_isometry_refl B u hb))

#print axioms expand_inverse
#print axioms expand_pull

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
