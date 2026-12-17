import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceProductSpan
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMinorOrthogonality
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalBorderPrefixKernel

/-! # The two orthogonality tests on a kernel of the leading trace minor

All columns of the inverse frame pair to zero with its initial
columns. For the standard frame only the first columns are tested,
using the kernel equation on the smaller product. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockTriangular (zeroMat matNeg matNeg_congr_matEq)
open RationalBorderMetric (cross pairRows endBlock)
open RationalBorderedColumns (minorBlock)
open RationalIntegralPlane
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm blockMetric)
open GaussianRationalSyntheticBounds (natCode)
open RationalLiftChainExchange (metricGram_congr_matEq)
open RationalLocalInversion (scaleMat)
open RationalMatrixTraceAndProjectors (metricGram)
open RationalMetricPairing (pairing_isometry)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {s : FrameInput n}
variable {P A u N f X J i V m : PTm n}

theorem CellSource.pull_gram (a : p.CellSource Γ l x z s P A u N f X J i) :
    let h := two*f
    let d := u*h
    let r := z.blocks*h
    let b := p.g*h
    let T := basisTraceGram p.E p.C h
    let G := traceForm T (lattice N p.g z.blocks h) u h
    let B := sourceColumns X b h r d
    Γ ⊢[PRAAx] matEq (metricGram G B d (r+h))
      (matNeg (endBlock (scaleMat (natCode N) T h h) r h) (r+h) (r+h)) (r+h) (r+h) := by
  intro h d r b T G B
  have dim : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks) := by rw [a.size]; exact .eqRefl _
  have size : Γ ⊢[PRAAx] u*h ≐ p.g*h+h+(z.blocks*h+z.blocks*h) := by ipra_rw [dim]; ipra_ring
  have st := basisTraceGram_symmetric _ _ _ _ a.field.andE₂.andE₁
  have row := lattice_frame_rows a.pos dim st a.hn a.sim.andE₂
  let y := coordinates P N p.g z.blocks h
  let F := inclusions b h r
  have rank := (eq_add_of_le a.pos).eqTrans (add_comm _ _)
  have part : Γ ⊢[PRAAx] p.g*h ≐ monus p.g one*h+h :=
    (congrMul rank (.eqRefl h)).eqTrans (by ipra_ring)
  have fr := inclusion_frame P N part size
  have gram := matEq_trans (y.product_pairing F row)
    (matNeg_congr_matEq (y.weighted_self (blockMetric T z.blocks h) T N fr))
  have iso := a.iso
  rw [a.metric] at iso
  have same := metricGram_congr_matEq (matEq_refl G d d) (a.pull_map size)
  exact matEq_trans (pairing_isometry G G z.motion B B d d (r+h) iso) (matEq_trans same gram)

theorem CellSource.minor_head (a : p.CellSource Γ l x z s P A u N f X J i)
    (small : Γ ⊢[PRAAx] le x.rank z.blocks) :
    let h := two*f
    let d := u*h
    let r := z.blocks*h
    let b := p.g*h
    let T := basisTraceGram p.E p.C h
    let G := traceForm T (lattice N p.g z.blocks h) u h
    let F := inclusions b h r
    let B := sourceColumns X b h r d
    let j := x.rank*h
    let M := sourceProducts X N p.g z.blocks h d
    (Γ ⊢[PRAAx] matEq (matMul (minorBlock M j (monus r j) h) V j j m) (zeroMat j m) j m) →
    (Γ ⊢[PRAAx] matEq (cross G F (matMul B V d j m) d j m) (zeroMat j m) j m) := by
  intro h d r b T G F B j M ker
  have dim : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks) := by rw [a.size]; exact .eqRefl _
  have size : Γ ⊢[PRAAx] u*h ≐ p.g*h+h+(z.blocks*h+z.blocks*h) := by ipra_rw [dim]; ipra_ring
  have st := basisTraceGram_symmetric _ _ _ _ a.field.andE₂.andE₁
  have row := lattice_frame_rows a.pos dim st a.hn a.sim.andE₂
  let y := coordinates P N p.g z.blocks h
  have prod := source_products P a.pos size a.hn (matEq_refl B d (r+h))
  have eq := matEq_trans (y.product_pairing B row)
    (matNeg_congr_matEq (matMul_congr_right _ _ _ _ prod))
  have hh := Common.one_le_mul _ _ Common.one_le_two a.hf
  exact RationalMetricGraph.Coordinates.minor_perp hh
    (eq_add_of_le (mul_le_mul_right h small)).eqSymm (.eqRefl _) eq ker

#print axioms CellSource.pull_gram
#print axioms CellSource.minor_head

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
