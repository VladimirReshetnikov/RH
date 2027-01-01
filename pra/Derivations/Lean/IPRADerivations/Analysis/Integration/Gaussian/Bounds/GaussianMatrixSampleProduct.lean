import IPRADerivations.Analysis.Integration.Gaussian.Bounds.GaussianMatrixObservation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixSumRight

/-! # Restricting a weighted observation before sampling

A fixed right factor can be applied separately at each word. Both
weighted observations generate complete rectangular tables, so the
resulting codes are equal even for empty rows or columns. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.GaussianGridMatrix

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.Table (coordinate_of_table)
open GaussianMatrixEnergy (scaledBody eachRightMap matrixSum_rightMap eachRightMap_scaledBody
  matScale_rightMap_of_same)
open GaussianRationalRightMapRank (rightMap)
open GaussianRightMapCode (coordinate_right_map)
open SpreadMatrixTrace (same_iff_coordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G : PTm 2} {x y U m k r : PTm n}

theorem Grid.sample_rightMap (q : Grid n) (J : PTm n)
    (h : Γ ⊢[PRAAx] eachRightMap F G (q.size J) x y U m k r) :
    Γ ⊢[PRAAx] rightMap (q.sample F J x m k) U m k r ≐ q.sample G J y m r := by
  have eq := matScale_rightMap_of_same q.factor (matrixSum_rightMap h)
  exact (coordinate_right_map _ _ _ _ _).eqSymm.eqTrans
    (((same_iff_coordinates _ _ _ _).iffMpr eq).eqTrans (coordinate_of_table _ _ _ _))

theorem Grid.weighted_rightMap (q : Grid n) (J : PTm n) (H : PTm 2) (z : PTm n)
    (h : Γ ⊢[PRAAx] eachRightMap F G (q.size J) x y U m k r) :
    Γ ⊢[PRAAx] rightMap (q.sample (scaledBody F H) J (pairT (pairT z x) (pairT m k)) m k) U m k r ≐
      q.sample (scaledBody G H) J (pairT (pairT z y) (pairT m r)) m r :=
  q.sample_rightMap J (eachRightMap_scaledBody H z h)

#print axioms Grid.sample_rightMap
#print axioms Grid.weighted_rightMap

end LeanProofs.IPRA.Analysis.GaussianGridMatrix
