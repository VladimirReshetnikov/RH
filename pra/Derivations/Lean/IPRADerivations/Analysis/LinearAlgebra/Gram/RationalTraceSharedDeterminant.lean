import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePrefixPairing
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFullDeterminant

/-! # Nonvanishing of the leading product minor at the computed shared cut

A kernel column determines a vector orthogonal to the initial standard
columns and the entire inverse frame. The common tail gives orthogonality
to the remaining standard columns. Expand the vector in the standard
frame and use disjointness below the cut. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockTriangular (zeroMat)
open RationalBorderMetric (pairRows extend_prefix prefix_perp tail_perp)
open RationalBorderedColumns (minorBlock)
open RationalIntegralPlane
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (basisTraceGram traceForm)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalInnerInverse (kernel kernel_zero nonzero_of_kernel_zero)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {s : FrameInput n}
variable {P A u N f X J i V m : PTm n}

theorem CellSource.minor_kernel (a : p.CellSource Γ l x z s P A u N f X J i)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) X)
    (small : Γ ⊢[PRAAx] le x.rank z.blocks) :
    let h := two*f
    let d := u*h
    let r := z.blocks*h
    let j := x.rank*h
    let M := sourceProducts X N p.g z.blocks h d
    let D := minorBlock M j (monus r j) h
    (Γ ⊢[PRAAx] x.rank ≐ cutRank X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] flagComparisons X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] matEq (matMul D V j j m) (zeroMat j m) j m) →
    (Γ ⊢[PRAAx] matEq V (zeroMat j m) j m) := by
  intro h d r j M D rank tests ker
  let F := inclusions (p.g*h) h r
  let B := sourceColumns X (p.g*h) h r d
  let G := traceForm (basisTraceGram p.E p.C h) (lattice N p.g z.blocks h) u h
  have width := (eq_add_of_le (mul_le_mul_right h small)).eqSymm
  have size : Γ ⊢[PRAAx] j+(monus r j+h) ≐ r+h :=
    (add_assoc _ _ _).eqSymm.eqTrans (congrAdd width (.eqRefl h))
  have first := a.first_of_search lin small rank tests
  have other := prefix_perp V m width a.pull_gram
  have perp := tail_perp size (a.pull_tail small tests first) (a.minor_head small ker) other
  have pad := extend_prefix B V d h m width
  have nil := matEq_trans (matMul_congr_right (pairRows G F d (r+h)) (r+h) d m pad) perp
  exact a.pull_disjoint small rank tests (matEq_trans (a.expand_perp nil) pad)

theorem CellSource.shared_determinant (a : p.CellSource Γ l x z s P A u N f X J i)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u (two*f) X)
    (small : Γ ⊢[PRAAx] le x.rank z.blocks) :
    let h := two*f
    let d := u*h
    let r := z.blocks*h
    let j := x.rank*h
    let M := sourceProducts X N p.g z.blocks h d
    let D := minorBlock M j (monus r j) h
    (Γ ⊢[PRAAx] x.rank ≐ cutRank X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] flagComparisons X (p.g*h) d z.blocks h) →
    (Γ ⊢[PRAAx] nonzero (determinant D j)) := by
  intro h d r j M D rank tests
  exact nonzero_of_kernel_zero
    (a.minor_kernel (V := kernel D j j) (m := j) lin small rank tests (kernel_zero D j j))

#print axioms CellSource.minor_kernel
#print axioms CellSource.shared_determinant

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
