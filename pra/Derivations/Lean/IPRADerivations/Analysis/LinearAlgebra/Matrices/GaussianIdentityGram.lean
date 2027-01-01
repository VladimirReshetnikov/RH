import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations

/-! The Gram matrix of a Gaussian identity table is the same table,
including equality of codes at dimension zero. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open LeanProofs.IPRA.Foundations.Table (coordinate_of_table)
open GaussianRightMapCode (coordinate_right_map)
open SpreadCodedMatrixAlgebra (matId adjoint_id matId_canonical rightMap_id_left)
open SpreadMatrixTrace (chain post same_iff_coordinates)
open SpreadOrthogonalProjector (adjoint gram)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gram_matId (m : PTm n) :
    Γ ⊢[PRAAx] gram (matId m) m m ≐ matId m := by
  have h := chain (post (matId m) m (adjoint_id (Γ := Γ) m))
    (rightMap_id_left _ _ _ (matId_canonical _))
  exact (coordinate_right_map (adjoint (matId m) m m) (matId m) m m m).eqSymm.eqTrans
    (((same_iff_coordinates _ _ _ _).iffMpr h).eqTrans (coordinate_of_table _ _ _ _))

#print axioms gram_matId

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
