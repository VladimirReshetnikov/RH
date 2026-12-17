import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceProductSpan
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalProductKernel

/-! # Nonvanishing of the full product at the upper cut

Test the full product on its computed kernel. Every such column
gives a common family by orthogonality, and independence at the
upper cut kills its coefficients. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalInnerInverse (kernel kernel_zero nonzero_of_kernel_zero)
open RationalIntegralPlane
open RationalMatrixAlgebra
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalStarAlgebraTraceForm (basisTraceGram_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {s : FrameInput n}
variable {P A u N f X J i V m : PTm n}

theorem CellSource.product_expansion (a : p.CellSource Γ l x z s P A u N f X J i) :
    let h := two*f
    let d := u*h
    let r := z.blocks*h
    let b := p.g*h
    let F := inclusions b h r
    let B := sourceColumns X b h r d
    let W := matMul B V d (r+h) m
    let y := coordinates P N p.g z.blocks h
    let U := matMul (y.tailRows h d r) W (r+h) d m
    let M := sourceProducts X N p.g z.blocks h d
    (Γ ⊢[PRAAx] matEq (matMul M V (r+h) (r+h) m) (zeroMat (r+h) m) (r+h) m) →
    (Γ ⊢[PRAAx] matEq (matMul F U d (r+h) m) W d m) := by
  intro h d r b F B W y U M ker
  have dim : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks) := by rw [a.size]; exact .eqRefl _
  have size : Γ ⊢[PRAAx] u*h ≐ p.g*h+h+(z.blocks*h+z.blocks*h) := by ipra_rw [dim]; ipra_ring
  have st := basisTraceGram_symmetric _ _ _ _ a.field.andE₂.andE₁
  have row := lattice_frame_rows a.pos dim st a.hn a.sim.andE₂
  have prod := source_products P a.pos size a.hn (matEq_refl B d (r+h))
  have nil := matEq_trans (matMul_congr_left V (r+h) (r+h) m prod) ker
  exact a.expand_perp (V := V) (m := m) (y.product_perp row nil)

theorem CellSource.full_determinant (a : p.CellSource Γ l x z s P A u N f X J i)
    (large : Γ ⊢[PRAAx] lt z.blocks x.rank) :
    let h := two*f
    let d := u*h
    let w := z.blocks*h+h
    let M := sourceProducts X N p.g z.blocks h d
    (Γ ⊢[PRAAx] x.rank ≐ cutRank X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] nonzero (determinant M w)) := by
  intro h d w M rank
  have eq := a.product_expansion (V := kernel M w w) (m := w) (kernel_zero M w w)
  exact nonzero_of_kernel_zero (a.pull_full_disjoint large rank eq)

#print axioms CellSource.product_expansion
#print axioms CellSource.full_determinant

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
