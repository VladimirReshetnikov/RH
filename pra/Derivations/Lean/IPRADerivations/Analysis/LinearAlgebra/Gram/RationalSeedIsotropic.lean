import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalFrameColumns

/-! # Reading the isotropic columns of a frame

Restrict the coordinate equations to the first r columns. Only
the dual coordinates survive, where the image is the identity. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph

open_ipra
open RationalBlockMatrices (hcatMat subMat)
open RationalBlockPartitions (upper)
open RationalBlockTriangular (zeroMat)
open RationalBorderPairing (hcat_zero)
open RationalLocalDefect (matMul_subMat_cols matEq_subMat_hcat_left)
open RationalLocalLattice (matEq_subMat_zero)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {Y d r h p : PTm n}

theorem first_image {A B L : PTm n}
    (image : Γ ⊢[PRAAx] matEq (matMul L Y p d (r+h)) (hcatMat A B p r h) p (r+h)) :
    Γ ⊢[PRAAx] matEq (matMul L (subMat Y zero zero d r) p d r) A p r := by
  have bound := le_add_right (Γ := Γ) r h
  refine matEq_trans (matMul_subMat_cols L Y p d zero r (r+h)
    (le_congr (zero_add r).eqSymm (.eqRefl _) bound)) ?_
  exact matEq_trans (matEq_subMat_zero (le_refl p) bound image) (matEq_subMat_hcat_left A B p r h)

theorem Coordinates.isotropic_rows (x : Coordinates n)
    (fr : Γ ⊢[PRAAx] x.frame Y p h r d)
    (dual : Γ ⊢[PRAAx] matEq (matMul x.dual Y r d (r+h)) (upper r h) r (r+h)) :
    let X := subMat Y zero zero d r
    Γ ⊢[PRAAx] matEq (matMul x.pos X p d r) (zeroMat p r) p r ⋏
      matEq (matMul x.negPart X h d r) (zeroMat h r) h r ⋏
      matEq (matMul x.constraint X r d r) (zeroMat r r) r r ⋏
      matEq (matMul x.dual X r d r) (identityMat r) r r := by
  have pos := first_image (matEq_trans fr.andE₁ (matEq_symm (hcat_zero p r h)))
  have neg := first_image (matEq_trans fr.andE₂.andE₂ (matEq_symm (Coordinates.last_reader r h)))
  have ker := first_image (matEq_trans fr.andE₂.andE₁ (matEq_symm (hcat_zero r r h)))
  exact .andI pos (.andI neg (.andI ker (first_image dual)))

#print axioms Coordinates.isotropic_rows

end LeanProofs.IPRA.Analysis.RationalMetricGraph
