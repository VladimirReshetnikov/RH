import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalChartSection

/-! # Recovering the final coordinates of the reordered chart

Group the positive and constrained rows first. The transported
seed vanishes there and gives the identity on the remaining
dual and negative rows. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockPartitions (upper block_rows)
open RationalBlockRank (stack_zero)
open RationalBlockTriangular (zeroMat matMul_vcat_left matEq_vcatMat)
open RationalLocalDefect (matEq_identityMat_blockDiag)
open RationalMatrixAlgebra
open RationalMetricPairing (inverse_image)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p h d r F Y : PTm n}

def front (z : Coordinates n) (p d r : PTm n) := vcatMat z.pos z.constraint p r d

def tailRows (z : Coordinates n) (h d r : PTm n) := vcatMat z.dual z.negPart r h d

theorem chart_tail (z : Coordinates n)
    (image : Γ ⊢[PRAAx] z.frame Y p h r d)
    (dual : Γ ⊢[PRAAx] matEq (matMul z.dual Y r d (r+h)) (upper r h) r (r+h)) :
    Γ ⊢[PRAAx] matEq (matMul (z.front p d r) Y (p+r) d (r+h)) (zeroMat (p+r) (r+h)) (p+r) (r+h) ⋏
      matEq (matMul (z.tailRows h d r) Y (r+h) d (r+h)) (identityMat (r+h)) (r+h) (r+h) := by
  have last := matEq_trans image.andE₂.andE₂ (matEq_symm (last_reader r h))
  refine .andI (stack_zero image.andE₁ image.andE₂.andE₁)
    (matEq_trans (matMul_vcat_left _ _ Y r h d (r+h)) ?_)
  exact matEq_trans (matEq_vcatMat dual last) (matEq_symm
    (matEq_trans (matEq_identityMat_blockDiag r h) (block_rows (identityMat r) (identityMat h) r h)))

theorem pulled_tail (x : Coordinates n) (dim : Γ ⊢[PRAAx] d ≐ p+h+(r+r))
    (nz : Γ ⊢[PRAAx] nonzero (determinant (x.chart p h d r) d))
    (hf : Γ ⊢[PRAAx] nonzero (determinant F d)) :
    let z := x.compose F p h d r
    let Y := x.pulled F p h d r
    Γ ⊢[PRAAx] matEq (matMul (z.front p d r) Y (p+r) d (r+h)) (zeroMat (p+r) (r+h)) (p+r) (r+h) ⋏
      matEq (matMul (z.tailRows h d r) Y (r+h) d (r+h)) (identityMat (r+h)) (r+h) (r+h) := by
  intro z Y
  have seed := x.seed_rows dim nz
  have map := inverse_image (x.seed p h d r) (r+h) hf
  refine z.chart_tail (x.frame_compose seed.andE₁ map) ?_
  exact matEq_trans (matMul_assoc x.dual F Y r d d (r+h))
    (matEq_trans (matMul_congr_right x.dual r d (r+h) map) seed.andE₂)

#print axioms chart_tail
#print axioms pulled_tail

end LeanProofs.IPRA.Analysis.RationalMetricGraph.Coordinates
