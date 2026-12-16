import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageLattice
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockPartitions
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalImageTransport

/-! # Adjusting lifts to a level without changing their prescribed images

The first row block of the lift must become divisible by M.
Use just the rank of the two maps stacked on that block.
The adjusted lift still satisfies the homogeneous constraints and
maps to the original image after the same column change. -/

set_option autoImplicit false
set_option maxHeartbeats 580000
set_option maxRecDepth 8400

namespace LeanProofs.IPRA.Analysis.RationalLevelColumns

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open PairedDiscriminants (magnitude)
open RationalBlockMatrices (vcatMat hcatMat subst_vcatMat)
open RationalBlockPartitions (top bot)
open RationalBlockTriangular (zeroMat matMul_zero_left)
open RationalDeterminantPrimeIntegral (integerMatrix)
open RationalImageLattice (solution basis preimage solve)
open RationalImageTransport (transport integer_columns)
open RationalIntegralBlocks (integerRect)
open RationalIntegralProjection (rank)
open RationalLocalInversion (scaleMat subst_scaleMat)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B C D V X Y Z S M a b m k p r : PTm n}

def adjusted (Y Z S m k p M : PTm n) :=
  vcatMat (scaleMat (natCode M) Y m p) (matMul Z S k p p) m k p

ipra_subst adjusted [subst_vcatMat,subst_scaleMat,subst_natCode,subst_matMul]

def lifts (A B C D V X Z a b m k p : PTm n) :=
  matEq (matMul (hcatMat A B a m k) (vcatMat X Z m k p) a (m+k) p) (zeroMat a p) a p ⋏
  matEq (matMul (hcatMat C D b m k) (vcatMat X Z m k p) b (m+k) p) V b p

def atLevel (A B C D V Y Z S a b m k p M r : PTm n) :=
  integerMatrix S p ⋏ nonzero (determinant S p) ⋏ le (magnitude (determinant S p)) (pw M r) ⋏
  integerRect Y m p ⋏ integerRect (adjusted Y Z S m k p M) (m+k) p ⋏
  lifts A B C D (matMul V S b p p) (scaleMat (natCode M) Y m p) (matMul Z S k p p) a b m k p

theorem adjust
    (iz : Γ ⊢[PRAAx] integerRect Z k p)
    (src : Γ ⊢[PRAAx] lifts A B C D V X Z a b m k p)
    (sol : Γ ⊢[PRAAx] solution (vcatMat A C a b m) X S Y (a+b) m p M r) :
    Γ ⊢[PRAAx] atLevel A B C D V Y Z S a b m k p M r := by
  unfold solution at sol
  ipra_rcases sol as ⟨is,ns,cost,iy,eq⟩
  have orth := transport eq (top A C a b m) src.andE₁
  have image := transport eq (bot A C a b m) src.andE₂
  exact .andI is (.andI ns (.andI cost (.andI iy (.andI (integer_columns M iy iz is)
    (.andI (matEq_trans orth (matMul_zero_left a p p S)) image)))))

theorem construct (ix : Γ ⊢[PRAAx] integerRect X m p)
    (iz : Γ ⊢[PRAAx] integerRect Z k p) (hm : Γ ⊢[PRAAx] le one M)
    (src : Γ ⊢[PRAAx] lifts A B C D V X Z a b m k p)
    (hr : Γ ⊢[PRAAx] le (rank (vcatMat A C a b m) (a+b) m) r) :
    let P := vcatMat A C a b m
    Γ ⊢[PRAAx] atLevel A B C D V (preimage P X (a+b) m p M) Z (basis P X (a+b) m p M)
      a b m k p M r :=
  adjust iz src (solve ix hm hr)

#print axioms construct

end LeanProofs.IPRA.Analysis.RationalLevelColumns
