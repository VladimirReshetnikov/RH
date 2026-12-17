import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneExtension
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTransportIsotropic

/-! # Read both isotropic blocks directly from a source matrix

The common transport fixes the standard columns, so pulling them
through AX amounts to applying the inverse of X alone. Neither the
positive block nor the similarity appears in the resulting pair.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.RationalIntegralPlane

open_ipra
open RationalBlockMatrices (hcatMat subMat)
open RationalBlockTriangular (matNeg matNeg_congr_matEq matEq_hcatMat)
open RationalKernelProduct (cancel_left)
open RationalLocalLattice (matEq_subMat_zero)
open RationalMatrixAlgebra
open RationalMetricPairing (inverse_image)
open RationalPositiveDefiniteInverse (ratInv)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T P N g t h A B X d p r : PTm n}

def sourceColumns (X p h r d : PTm n) :=
  matMul (ratInv X d) (inclusions p h r) d d (r+h)

def sourcePair (X p h r d : PTm n) :=
  let C := fun Y => matNeg (subMat Y zero zero d r) d r
  hcatMat (C (inclusions p h r)) (C (sourceColumns X p h r d)) d r r

theorem pull_inclusions (A B : PTm n)
    (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r)) (nx : Γ ⊢[PRAAx] nonzero (determinant X d)) :
    let F := matMul (extendPositive A B p h r) X d d d
    Γ ⊢[PRAAx] matEq (matMul F (sourceColumns X p h r d) d d (r+h)) (inclusions p h r) d (r+h) := by
  let U := extendPositive A B p h r
  exact matEq_trans (matMul_assoc U X _ d d d (r+h))
    (matEq_trans (matMul_congr_right U d d (r+h) (inverse_image _ _ nx))
      (extension_fixes A B dim))

theorem source_columns (pos : Γ ⊢[PRAAx] le one g) (dim : Γ ⊢[PRAAx] d ≐ g*h+h+(t*h+t*h))
    (nx : Γ ⊢[PRAAx] nonzero (determinant X d)) :
    let p := g*h
    let r := t*h
    let x := coordinates P N g t h
    let F := matMul (extendPositive A B p h r) X d d d
    (Γ ⊢[PRAAx] nonzero (determinant ((x.weighted T t h d).chart p h d r) d)) →
    (Γ ⊢[PRAAx] nonzero (determinant F d)) →
    (Γ ⊢[PRAAx] matEq (x.pulled F p h d r) (sourceColumns X p h r d) d (r+h) ⋏
      matEq (x.isotropicPair F p h d r) (sourcePair X p h r d) d (r+r)) := by
  intro p r x F chart nz
  have seed := plane_seed (P := P) (N := N) (T := T) pos dim chart
  have eq := cancel_left nz (matEq_trans (inverse_image (x.seed p h d r) (r+h) nz)
    (matEq_trans seed (matEq_symm (pull_inclusions A B dim nx))))
  have cols := le_add_right (Γ := Γ) r h
  exact .andI eq (matEq_hcatMat
    (matNeg_congr_matEq (matEq_subMat_zero (le_refl d) cols seed))
    (matNeg_congr_matEq (matEq_subMat_zero (le_refl d) cols eq)))

#print axioms source_columns

end LeanProofs.IPRA.Analysis.RationalIntegralPlane
