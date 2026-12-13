import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeFull
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeIntegral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeExact

/-! Full-rank splitting with an integral change of basis and an integral
inverse over the original lattice, before applying the p-neighbor scaling. -/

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

open SpreadNeighborSplitWeak (hensel_of_model)

theorem frame_support (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hq : Γ ⊢[PRAAx] le one q) (a : Γ ⊢[PRAAx] rem p (progression q) ≐ one) :
    let U := expand (frame (shear p q) (invRoot p q)) two (halfRank s e)
    Γ ⊢[PRAAx] model p one (halfRank s e) (gram s e U) (width s e) := by
  let X := shear p q
  let W := invRoot p q
  have h := unimodular_columns hp hq a
  exact tower_support s e hp
    (qDivisible_congr _ _ (binary_norm lo (four00 X (X*W+one) one W)
      (four10 X (X*W+one) one W)).eqSymm (value_zero hp (cube_pos hp) (cube_power p) h.andE₁))
    (qDivisible_congr _ _ (binary_norm hi (four01 X (X*W+one) one W)
      (four11 X (X*W+one) one W)).eqSymm (value_zero hp (cube_pos hp) (cube_power p) h.andE₂))

def chartFrame (s e p : PTm n) := expand
  (frame (shear p (modulus s e)) (invRoot p (modulus s e))) two (halfRank s e)
def chartBack (s e p : PTm n) := expand
  (back (shear p (modulus s e)) (invRoot p (modulus s e))) two (halfRank s e)

theorem integral_split (s e r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let N := width s e
    let k := halfRank s e
    let U := chartFrame s e p
    let F := chartBack s e p
    let G' := neighbor s e U p k
    let K := towerLattice s e
    let Fr := henselLiftOfApprox p (num 9239 * modulus s e) one (towerLatticeInv s e) G' K F N r
    Γ ⊢[PRAAx] integerCells U N ⋏ integerCells F N ⋏ same (rightMap U F N N N) (matId N) N N ⋏
      matIntegral p G' N N ⋏ matDivisible p r (matSub (pull G' Fr N) K N N) N N ⋏
      matIntegral p Fr N N ⋏ matDivisible p one (matSub Fr F N N) N N := by
  have h := tower_room s e hp a
  have b := expanded_frame (Γ := Γ) (shear p (modulus s e)) (invRoot p (modulus s e)) (halfRank s e)
  exact .andI b.andE₁ (.andI b.andE₂.andE₁ (.andI b.andE₂.andE₂
    (hensel_of_model s e (chartFrame s e p) p (halfRank s e) one (chartBack s e p) r
      hp (le_refl one) h.andE₂ (matIntegral_of_integerCells hp b.andE₁)
      (tensor_canonical (expand_spec _ _ _)) (matIntegral_of_integerCells hp b.andE₂.andE₁)
      b.andE₂.andE₂ (frame_support s e hp h.andE₁ a))))

#print axioms integral_split

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
