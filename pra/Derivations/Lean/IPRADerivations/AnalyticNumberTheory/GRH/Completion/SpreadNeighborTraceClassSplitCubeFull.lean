import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeProgram

/-!
# Full split rank at every prime of the prescribed progression

The explicit binary chart tensored with the identity on the cyclotomic factor
supplies the initial approximation. Only primality and the progression remain
on the prime, and the final requested precision r is free.
-/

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

theorem tower_room (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    Γ ⊢[PRAAx] le one (modulus s e) ⋏ le (succ (num 4 * phi (modulus s e))) p := by
  have h : Γ ⊢[PRAAx] le one (num 3 * pw (num 3) e * pw two s) := by
    exact Common.one_le_mul _ _ (Common.one_le_mul _ _ (by ipra_le!)
      (pw_one_le (by ipra_le!) _)) (pw_one_le Common.one_le_two _)
  have hq : Γ ⊢[PRAAx] le two (modulus s e) := by unfold modulus; ipra_le! with [h]
  have b := lower_modulus hq a
  have r : Γ ⊢[PRAAx] le (modulus s e) p := by
    ipra_cases (lt_or_le p (modulus s e)) as [small,large] with [hp,hq,b]
    · have z := (Euler.rem_small hq small).eqSymm.eqTrans b
      exact .botE _ (lt_irrefl one _ (le_congr (.eqRefl _) z hp.andE₁))
    exact large
  refine .andI (le_trans Common.one_le_two hq) (le_trans ?_ r)
  unfold modulus
  ipra_rw [SpreadNeighborOrdinaryConductor.tower_totient s e]
  ipra_le! with [h]

theorem full_split (s e r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let A := basisCube p (modulus s e)
    let B := dualCube p (modulus s e)
    let N := width s e
    let k := halfRank s e
    let U := expand A two k
    let F := expand B two k
    let G' := neighbor s e U p k
    let K := towerLattice s e
    let Fr := henselLiftOfApprox p (num 9239 * modulus s e) one (towerLatticeInv s e) G' K F N r
    Γ ⊢[PRAAx] matIntegral p G' N N ⋏ matDivisible p r (matSub (pull G' Fr N) K N N) N N ⋏
      matIntegral p Fr N N ⋏ matDivisible p one (matSub Fr F N N) N N := by
  have h := tower_room s e hp a
  have inv := binary_inverse hp h.andE₁ a
  exact tower_binary s e r hp h.andE₂
    (four_chart _ _ _ _ hp).andE₂ (four_chart _ _ _ _ hp).andE₂
    (matDivisible_mono hp (Common.one_le_succ _) inv) (binary_diagonal hp h.andE₁ a)

#print axioms full_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
