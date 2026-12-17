import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalKernelSpanRank
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSharedListTorsion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalStackedKernel

/-! # Dimension of the common isotropic columns

Each side supplies k generators, but the first k already span the
common space. Only one of the two leading minors is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockRank (unstack_zero)
open RationalBlockTriangular (zeroMat)
open RationalBorderedColumns (minorBlock read_minor tailBlock)
open RationalFrameIndex (kernel_span_rank split_basis basis kill_basis)
open RationalIntegralBlocks (integerRect)
open RationalIntegralProjection (rank)
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F B A C A' C' G p h d j k : PTm n}

theorem shared_rank (x y : Coordinates n) (N : PTm n)
    (front : Γ ⊢[PRAAx] x.frame F p h (j+k) d) (back : Γ ⊢[PRAAx] y.frame B p h (j+k) d)
    (tail : Γ ⊢[PRAAx] matEq (matMul B
      (vcatMat (tailBlock A j k) (zeroMat h k) (j+k) h k) d (j+k+h) k)
      (matMul F (vcatMat C (zeroMat h k) (j+k) h k) d (j+k+h) k) d k)
    (rev : Γ ⊢[PRAAx] matEq (matMul F
      (vcatMat (tailBlock A' j k) (zeroMat h k) (j+k) h k) d (j+k+h) k)
      (matMul B (vcatMat C' (zeroMat h k) (j+k) h k) d (j+k+h) k) d k)
    (inv : Γ ⊢[PRAAx] matEq (matMul G (signedColumns F d (j+k)) (j+k) d (j+k))
      (identityMat (j+k)) (j+k) (j+k))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (minorBlock (y.products F N h (j+k) d) j k h) j)) :
    Γ ⊢[PRAAx] rank (sharedTails F B A A' d j k) d (k+k) ≐ k :=
  kernel_span_rank inv (y.read_signed F N h (j+k) d) (read_minor nz) (shared_span A' tail)
    (unstack_zero (x.shared_zero y N front back tail rev)).andE₁

theorem shared_basis (x y : Coordinates n) (N : PTm n)
    (front : Γ ⊢[PRAAx] x.frame F p h (j+k) d) (back : Γ ⊢[PRAAx] y.frame B p h (j+k) d)
    (tail : Γ ⊢[PRAAx] matEq (matMul B
      (vcatMat (tailBlock A j k) (zeroMat h k) (j+k) h k) d (j+k+h) k)
      (matMul F (vcatMat C (zeroMat h k) (j+k) h k) d (j+k+h) k) d k)
    (rev : Γ ⊢[PRAAx] matEq (matMul F
      (vcatMat (tailBlock A' j k) (zeroMat h k) (j+k) h k) d (j+k+h) k)
      (matMul B (vcatMat C' (zeroMat h k) (j+k) h k) d (j+k+h) k) d k)
    (inv : Γ ⊢[PRAAx] matEq (matMul G (signedColumns F d (j+k)) (j+k) d (j+k))
      (identityMat (j+k)) (j+k) (j+k))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (minorBlock (y.products F N h (j+k) d) j k h) j)) :
    let T := sharedTails F B A A' d j k
    let U := basis T d (k+k)
    let R := RationalFrameIndex.reader T d (k+k)
    let b := j+k+h
    Γ ⊢[PRAAx] integerRect U d k ⋏ integerRect R k d ⋏
      matEq (matMul R U k d k) (identityMat k) k k ⋏
      matEq (matMul (x.oppositeRows y N h (j+k) d) U (b+b) d k) (zeroMat (b+b) k) (b+b) k := by
  have size := x.shared_rank y N front back tail rev inv nz
  ipra_rcases split_basis size as ⟨iu,ir,left⟩
  have kill := kill_basis (x.shared_zero y N front back tail rev)
  dsimp only at kill
  ipra_rw [size] at kill using [subst_matEq,subst_matMul,RationalBlockTriangular.subst_zeroMat]
  exact .andI iu (.andI ir (.andI left kill))

#print axioms shared_rank
#print axioms shared_basis

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
