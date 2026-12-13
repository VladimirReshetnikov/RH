import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeSupport

/-! Identify the two tensor factors at the literal totient width used by
the Hensel lift. The second factor is integral and self-adjoint. -/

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

open SpreadNeighborSplitWeak (width modulus tower_width gram neighbor model hensel_of_finite_chart)
open SpreadCodedCyclotomicGramInverse
  (towerLattice towerAlpha towerBeta iterWidth iterForm iter_spec ordinaryCycForm)
open SpreadCodedTowerHenselSeed
  (self_adjoint_congr_dim self_adjoint_iter matIntegral_congr_dim matIntegral_of_integerCells
   towerLatticeInv henselLiftOfApprox)
open SpreadNeighborOrdinaryConductor (bases exponents bases_guard)
open GaussianScalarColumnSelection (cell_congr)
open LeanProofs.IPRA.AnalyticNumberTheory.Totient (phi)

def halfRank (s e : PTm n) := phi (modulus s e)
def residual (s e : PTm n) := ordinaryCycForm towerAlpha towerBeta (pairT s e)

private theorem change_width {a b : PTm n} (A B : PTm n) (e : Γ ⊢[PRAAx] a ≐ b) :
    Γ ⊢[PRAAx] isKron (kron A B two two a a) A B two two b b := by
  have r : Γ ⊢[PRAAx] kron A B two two a a ≐ kron A B two two b b := by
    ipra_congr (kron (var 0) (var 1) two two (var 2) (var 2) : PTm 3)
      with [.eqRefl A, .eqRefl B, e] using [subst_kron]
  refine tensor_congr (kron_isKron A B two two b b) ?_ (same_refl _ _ _) (same_refl _ _ _)
  unfold same SpreadMatrixTrace.row
  ipra_enter [hi,hj] with [r] using [subst_kron]
  exact cell_congr r (.eqRefl _) (.eqRefl _)

theorem tower_data (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    let u := halfRank s e
    let B := residual s e
    Γ ⊢[PRAAx] isKron (towerLattice s e) block B two two u u ⋏
      canonicalCells B u u ⋏ matIntegral p B u u := by
  let E := exponents towerAlpha towerBeta
  let x := pairT s e
  have w : Γ ⊢[PRAAx] iterWidth bases E (num 5) x ≐ halfRank s e :=
    Common.mul_cancel_eq (Common.pos_of_one_le Common.one_le_two) (tower_width s e)
  have a := iter_spec (Γ := Γ) bases E (num 5) x (bases_guard _ _)
  have b := (self_adjoint_iter (Γ := Γ) bases E (num 5) x).andE₁
  exact .andI (change_width _ _ w) (.andI (canonical_of_self_adjoint (self_adjoint_congr_dim w b))
    (matIntegral_congr_dim w w (matIntegral_of_integerCells hp a.andE₂.andE₂.andE₁)))

theorem tower_support {r : PTm n} (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (z : Γ ⊢[PRAAx] qDivisible p (succ (succ r)) (cell (pull block A two) zero zero))
    (o : Γ ⊢[PRAAx] qDivisible p (succ (succ r)) (cell (pull block A two) one one)) :
    let u := halfRank s e
    Γ ⊢[PRAAx] model p r u (gram s e (expand A two u)) (width s e) := by
  have b := tower_data s e hp
  exact tensor_model hp (expand_pull A b.andE₁ b.andE₂.andE₁) z o b.andE₂.andE₂

#print axioms tower_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
