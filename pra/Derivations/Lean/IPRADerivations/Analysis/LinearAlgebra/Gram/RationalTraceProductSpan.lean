import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalWeightedFrameExpansion
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceCutPull

/-! # Orthogonality to the standard trace frame gives a common family

Use the original inverse columns directly. The positive correction
fixes the standard frame, so the action in the isometry hypothesis
sends these columns back to the same frame. -/

set_option autoImplicit false
set_option maxHeartbeats 700000
set_option maxRecDepth 29000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockTriangular (zeroMat)
open RationalBorderMetric (pairRows)
open RationalIntegralPlane
open RationalMatrixAlgebra
open RationalMetricGraph (trace_symmetric trace_positive scale_symmetric scale_positive)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {s : FrameInput n}
variable {P A u N f X J i V m : PTm n}

theorem CellSource.pull_map (a : p.CellSource Γ l x z s P A u N f X J i) :
    let h := two*f
    let d := u*h
    let r := z.blocks*h
    let b := p.g*h
    let F := inclusions b h r
    let B := sourceColumns X b h r d
    (Γ ⊢[PRAAx] d ≐ b+h+(r+r)) →
    (Γ ⊢[PRAAx] matEq (matMul z.motion B d d (r+h)) F d (r+h)) := by
  intro h d r b F B size
  rw [a.motion]
  unfold positiveAction
  exact pull_inclusions (X := X) (p := b) (h := h) (r := r) (d := d) A
    (RationalIntegralPlane.correction A N (monus p.g one*h) b h) size a.nx

theorem CellSource.expand_perp (a : p.CellSource Γ l x z s P A u N f X J i) :
    let h := two*f
    let d := u*h
    let r := z.blocks*h
    let b := p.g*h
    let T := basisTraceGram p.E p.C h
    let G := traceForm T (lattice N p.g z.blocks h) u h
    let F := inclusions b h r
    let B := sourceColumns X b h r d
    let W := matMul B V d (r+h) m
    let y := coordinates P N p.g z.blocks h
    let U := matMul (y.tailRows h d r) W (r+h) d m
    (Γ ⊢[PRAAx] matEq (matMul (pairRows G F d (r+h)) W (r+h) d m) (zeroMat (r+h) m) (r+h) m) →
    (Γ ⊢[PRAAx] matEq (matMul F U d (r+h) m) W d m) := by
  intro h d r b T G F B W y U perp
  have dim : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks) := by rw [a.size]; exact .eqRefl _
  have size : Γ ⊢[PRAAx] u*h ≐ p.g*h+h+(z.blocks*h+z.blocks*h) := by ipra_rw [dim]; ipra_ring
  have rank := (eq_add_of_le a.pos).eqTrans (add_comm _ _)
  have part : Γ ⊢[PRAAx] p.g*h ≐ monus p.g one*h+h :=
    (congrMul rank (.eqRefl h)).eqTrans (by ipra_ring)
  have st := basisTraceGram_symmetric _ _ _ _ a.field.andE₂.andE₁
  have pt := a.field.andE₂.andE₂.andE₂.andE₂
  have chart := lattice_chart a.pos dim st a.hn a.sim.andE₂
  have nz := lattice_nonsingular a.metric a.field a.pos dim
  have iso := a.iso
  rw [a.metric] at nz iso
  have base := inclusion_frame P N part size
  have dual := inclusion_dual (middleChange P N (monus p.g one*h) h) size
  have map := a.pull_map size
  exact y.weighted_expansion (T := T) (V := V) (m := m) size
    (trace_symmetric p.g st) (trace_positive p.g st pt) (scale_symmetric (natCode N) st)
    (scale_positive a.hn st pt) nz iso base dual map chart perp

#print axioms CellSource.pull_map
#print axioms CellSource.expand_perp

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
