import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations

/-! Scaling the left factor of a rectangular Gaussian product
scales its entire generated table. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianRightMapCode

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.Table (coordinate_of_table)
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra (matScale rightMap_scale_left)
open SpreadMatrixTrace (same_iff_coordinates)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem scale_left (c A X m k r : PTm n) :
    Γ ⊢[PRAAx] rightMap (matScale c A m k) X m k r ≐ matScale c (rightMap A X m k r) m r :=
  (coordinate_right_map (matScale c A m k) X m k r).eqSymm.eqTrans
    (((same_iff_coordinates _ _ _ _).iffMpr (rightMap_scale_left c A X m k r)).eqTrans
      (coordinate_of_table _ _ _ _))

#print axioms scale_left

end LeanProofs.IPRA.Analysis.GaussianRightMapCode
