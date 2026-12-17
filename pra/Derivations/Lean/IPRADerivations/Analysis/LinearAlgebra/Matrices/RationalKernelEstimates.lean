import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelProjection
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalRegularComplement

/-! # The regular part of the projection estimates

Use the same coefficients and argument as the weighted operator.
The regular projector and its distinguished row then require only
centrality and convolution idempotence. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData

open_ipra
open LeanProofs.IPRA.Combinatorics.WeightedTests.ResiduePivot.Coded.Simultaneous
  (total args total_pos)
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra (matEq_refl)
open RationalSymmetricFactorization (symmetric)
open Regular (central centralKernel convolutionIdempotent kernel_row kernel_idempotent symmetric_of_central)

variable {n : ℕ} {Γ : List (Fm PTm n)} {q p d f : PTm n}

def withKernel (D : ProjectionData n) (N u : PTm n) : ProjectionData n :=
  { D with regular := centralKernel D.coeff N u D.coeffArg, identity := zero }

theorem withKernel_model (D : ProjectionData n) (N u : PTm n) :
    Γ ⊢[PRAAx] (D.withKernel N u).kernelModel N u :=
  matEq_refl _ _ _

theorem withKernel_tests (D : ProjectionData n)
    (hq : Γ ⊢[PRAAx] le two q) (hp : Γ ⊢[PRAAx] le two p)
    (hc : Γ ⊢[PRAAx] central D.coeff (total q p d f) (args q p d f) D.coeffArg)
    (idem : Γ ⊢[PRAAx] convolutionIdempotent D.coeff (total q p d f) (args q p d f) D.coeffArg) :
    let N := total q p d f
    let K := D.withKernel N (args q p d f)
    Γ ⊢[PRAAx] lt K.identity N ⋏ symmetric K.regular N ⋏ idempotent K.regular N ⋏
      isRow K.coeff K.regular N K.identity K.coeffArg := by
  have h := kernel_idempotent hq hp idem
  exact .andI (total_pos d f hq hp) (.andI (symmetric_of_central hq hp hc h)
    (.andI h (kernel_row _ _ _ _ hq hp)))

#print axioms withKernel_tests

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy.ProjectionData
