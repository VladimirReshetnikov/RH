import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeTower

/-! Lift a binary chart at full split rank in the ordinary cyclotomic tower.
Only the binary inverse and binary isotropy are required. -/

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

theorem tower_binary (s e r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (room : Γ ⊢[PRAAx] le (succ (num 4 * phi (modulus s e))) p)
    (ha : Γ ⊢[PRAAx] matIntegral p A two two)
    (hb : Γ ⊢[PRAAx] matIntegral p B two two)
    (inv : Γ ⊢[PRAAx] matDivisible p one
      (matSub (rightMap A B two two two) (matId two) two two) two two)
    (diag : Γ ⊢[PRAAx] qDivisible p (succ two) (cell (pull block A two) zero zero) ⋏
      qDivisible p (succ two) (cell (pull block A two) one one)) :
    let N := width s e
    let k := halfRank s e
    let U := expand A two k
    let F := expand B two k
    let G' := neighbor s e U p k
    let K := towerLattice s e
    let Fr := henselLiftOfApprox p (num 9239 * modulus s e) one (towerLatticeInv s e) G' K F N r
    Γ ⊢[PRAAx] matIntegral p G' N N ⋏ matDivisible p r (matSub (pull G' Fr N) K N N) N N ⋏
      matIntegral p Fr N N ⋏ matDivisible p one (matSub Fr F N N) N N := by
  let k := halfRank s e
  have u := expand_spec (Γ := Γ) A two k
  have f := expand_spec (Γ := Γ) B two k
  have i := matIntegral_matId p k hp
  exact hensel_of_finite_chart s e _ p k one _ r hp (le_refl one) room
    (tensor_integral hp u ha i) (tensor_canonical f) (tensor_integral hp f hb i)
    (expand_inverse k hp inv) (tower_support s e hp diag.andE₁ diag.andE₂)

#print axioms tower_binary

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
