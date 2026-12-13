import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialDenominator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialInverse
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitPartialReturn

/-! The tower chart has a p-integral inverse for every chosen
rank. Lift the resulting isometry at any requested precision. -/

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
open SpreadNeighborSplitWeak (hensel_of_model)
open SpreadCodedTowerHenselSeed (henselLiftOfApprox towerLatticeInv)

def partialInverse (s e p k : PTm n) :=
  let u := halfRank s e
  partialBack (back (shear p (modulus s e)) (invRoot p (modulus s e)))
    (divideForm (residual s e) (residualScale s e) u) u k

theorem partial_inverse (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let U := partialFrame s e p k
    let F := partialInverse s e p k
    let N := width s e
    Γ ⊢[PRAAx] canonicalCells F N N ⋏ matIntegral p F N N ⋏
      same (rightMap U F N N N) (matId N) N N ⋏ same (rightMap F U N N N) (matId N) N N := by
  let X := shear p (modulus s e)
  let W := invRoot p (modulus s e)
  let u := halfRank s e
  have d := residual_unit s e hp a
  have v := (tower_data s e hp).andE₂.andE₂
  have b := divide_local hp d.andE₁ d.andE₂ v
  have t := divide_product d.andE₁ (residual_pair s e).andE₂.andE₂
  have f := back_frame (Γ := Γ) X W
  have y := matIntegral_of_integerCells hp (back_integer X W)
  exact .andI (rear_cells hk (tensor_canonical (expand_spec _ _ _))
    (tensor_canonical (kron_isKron _ _ _ _ _ _)))
    (.andI (rear_local hk (tensor_integral hp (expand_spec _ _ _) y (matIntegral_matId p u hp))
      (tensor_integral hp (kron_isKron _ _ _ _ _ _) y b))
      (.andI (partial_right hk f t) (partial_left hk f t)))

theorem partial_lift (s e r : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hk : Γ ⊢[PRAAx] le k (halfRank s e))
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let U := partialFrame s e p k
    let F := partialInverse s e p k
    let N := width s e
    let G' := neighbor s e U p k
    let K := towerLattice s e
    let Fr := henselLiftOfApprox p (num 9239 * modulus s e) one (towerLatticeInv s e) G' K F N r
    Γ ⊢[PRAAx] matIntegral p G' N N ⋏ matDivisible p r (matSub (pull G' Fr N) K N N) N N ⋏
      matIntegral p Fr N N ⋏ matDivisible p one (matSub Fr F N N) N N := by
  have t := partial_frame s e hp hk a
  have g := partial_inverse s e hp hk a
  exact hensel_of_model s e _ p k one _ r hp (le_refl one) (tower_room s e hp a).andE₂
    (matIntegral_of_integerCells hp t.andE₁) g.andE₁ g.andE₂.andE₁ g.andE₂.andE₂.andE₁ t.andE₂

#print axioms partial_inverse
#print axioms partial_lift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
