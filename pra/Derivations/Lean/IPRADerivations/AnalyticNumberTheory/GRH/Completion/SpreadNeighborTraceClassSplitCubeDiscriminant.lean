import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeDet
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadNeighborTraceClassSplitCubeUnimodular

/-! The actual full-rank neighbor preserves the tower determinant and
discriminant, and its discriminant is a unit at the chosen prime. -/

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

open GaussianScalarDeterminant (scalarDet)

theorem split_discriminant (s e : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (a : Γ ⊢[PRAAx] rem p (progression (modulus s e)) ≐ one) :
    let G' := neighbor s e (chartFrame s e p) p (halfRank s e)
    let N := width s e
    Γ ⊢[PRAAx] scalarDet G' N ≐ scalarDet (towerLattice s e) N ⋏
      detDisc G' N ≐ detDisc (towerLattice s e) N ⋏ neg (rem (detDisc G' N) p ≐ zero) := by
  have h : Γ ⊢[PRAAx] halfRank s e + halfRank s e ≐ width s e := by
    unfold halfRank width
    ipra_ring
  exact SpreadNeighborSplitWeak.tower_determinant s e (chartFrame s e p) p (halfRank s e)
    hp (tower_room s e hp a).andE₂ (le_congr h.eqSymm (.eqRefl _) (le_refl _))
    (frame_unit (shear p (modulus s e)) (invRoot p (modulus s e)) (halfRank s e))

#print axioms split_discriminant

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadNeighborSplitChart
