import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSourceJoint
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceFrameTransitions

/-! # Compute both frame transitions from the stored source data

Use the common projection with the additional negative row. Its image
ranks screen the generator counts. Independent sections supply both transitions. Specialize to the weighted
sections using the scales already computed for the two cuts. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair

open_ipra
open RationalIntegralPlane (coordinates positiveAction retain source_integral)
open RationalMatrixAlgebra (matMul)
open RationalPrimeValuation (nonzero)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open TraceProgram (of_order read_action weighted_section weighted_sizes frame_transitions weighted_has_section)

variable {n : ℕ} {Γ : List (Fm PTm n)} {z : MotionPair n} {mix : Bool}
variable {d : TraceDiagram n} {r : PairRow n} {P A X q D i H J : PTm n}

theorem maps_of_sections
    (chart : z.chart = coordinates P r.N d.g z.blocks (two*r.f))
    (transport : z.transport = positiveAction A r.N d.g z.blocks (two*r.f))
    (blocks : d.blocks = d.g) (width : d.width = z.blocks*(two*r.f)+two*r.f)
    (pos : Γ ⊢[PRAAx] le one d.g) (dim : Γ ⊢[PRAAx] z.u ≐ d.g+one+(z.blocks+z.blocks))
    (hm : Γ ⊢[PRAAx] le one r.M) (hn : Γ ⊢[PRAAx] le one r.N)
    (nz : Γ ⊢[PRAAx] nonzero (determinant z.transport (z.u*(two*r.f))))
    (ranks : Γ ⊢[PRAAx] z.jointRanks d r) :
    let h := two*r.f
    let a := z.u*h
    let k := z.blocks*h
    let w := (z.weightedFrame h (z.attachments mix r d P)).witness X q D i
    let p := (z.installGraphs d h).atRow mix r
    let V := if mix then d.V else d.U
    let O := RationalIntegralPlane.retractPositive P (monus d.g one*h) h
    (Γ ⊢[PRAAx] w.firstModel.sharedProjection (retain (monus d.g one*h) h (k+k)) H J O
      d.g z.u h (d.g*h)) →
    (Γ ⊢[PRAAx] w.pair.reductions r.M a) →
    (Γ ⊢[PRAAx] p.fieldData h) →
    (Γ ⊢[PRAAx] p.action r.N h d.U) → (Γ ⊢[PRAAx] p.action r.N h V) →
    w.firstModel.hasSection Γ d.U d.g z.u h →
    w.secondModel.hasSection Γ V d.g z.u h →
    (Γ ⊢[PRAAx] z.jointMaps mix d r P X q D i) := by
  intro h a k w p V O common red field ux uy first second
  have cols := congrArg (fun j => j*h) blocks
  have pair := frame_transitions (p := p) (z := w.firstModel) (y := w.secondModel)
    (x := w.pair.left) (v := w.pair.right) (A := A) (T := z.transport) (P := P)
    (u := z.u) (h := h) (U := d.U) (V := V) (N := r.N) (O := O)
    chart rfl rfl transport rfl rfl cols width pos hn dim nz common hm red.andE₁ red.andE₂
    field ux uy first second
  exact .andI ranks.andE₁ (.andI ranks.andE₂ pair)

#print axioms maps_of_sections

theorem joint_of_ranks
    (chart : z.chart = coordinates P r.N d.g z.blocks (two*r.f))
    (transport : z.transport = positiveAction A r.N d.g z.blocks (two*r.f))
    (blocks : d.blocks = d.g) (width : d.width = z.blocks*(two*r.f)+two*r.f)
    (pos : Γ ⊢[PRAAx] le one d.g) (dim : Γ ⊢[PRAAx] z.u ≐ d.g+one+(z.blocks+z.blocks))
    (hf : Γ ⊢[PRAAx] le one r.f) (hm : Γ ⊢[PRAAx] le one r.M) (hn : Γ ⊢[PRAAx] le one r.N)
    (nz : Γ ⊢[PRAAx] nonzero (determinant z.transport (z.u*(two*r.f))))
    (ord : Γ ⊢[PRAAx] ((z.installGraphs d (two*r.f)).atRow mix r).orderData r.f X q D i)
    (scale : Γ ⊢[PRAAx] (z.installGraphs d (two*r.f)).scales r.f)
    (ranks : Γ ⊢[PRAAx] z.jointRanks d r) :
    let h := two*r.f
    let a := z.u*h
    let k := z.blocks*h
    let w := (z.weightedFrame h (z.attachments mix r d P)).witness X q D i
    let p := (z.installGraphs d h).atRow mix r
    let V := if mix then d.V else d.U
    let O := RationalIntegralPlane.retractPositive P (monus d.g one*h) h
    (Γ ⊢[PRAAx] w.firstModel.sharedProjection (retain (monus d.g one*h) h (k+k)) H J O
      d.g z.u h (d.g*h)) →
    (Γ ⊢[PRAAx] w.pair.reductions r.M a) →
    (Γ ⊢[PRAAx] p.sourceTests (keys r).left w.firstModel d.U z.u r.N r.f z.X) →
    (Γ ⊢[PRAAx] p.sourceTests (keys r).right w.secondModel V z.u r.N r.f z.Y) →
    (Γ ⊢[PRAAx] p.weightedFrame w.firstModel w.pair.back.columns z.u w.pair.back.width r.N h) →
    (Γ ⊢[PRAAx] p.weightedFrame w.secondModel w.pair.forward.columns z.u w.pair.forward.width r.N h) →
    (Γ ⊢[PRAAx] z.jointMaps mix d r P X q D i) := by
  intro h a k w p V O common red left right first second
  have size : Γ ⊢[PRAAx] a ≐ d.g*h+h+(k+k) := by unfold a k; ipra_rw [dim]; ipra_ring
  have hh := Common.one_le_mul _ _ Common.one_le_two hf
  ipra_rcases of_order r.N ord as ⟨field,pow,real⟩
  have ix := (source_integral size red.andE₁.andE₂.andE₁).andE₂
  have iy := (source_integral size red.andE₂.andE₂.andE₁).andE₂
  have l := weighted_section hh hn field pow ix scale.andE₁.andE₂ first
  have m := weighted_section hh hn field pow iy scale.andE₂.andE₂ second
  have ax := left.andE₂.andE₁
  have ay := right.andE₂.andE₁
  have ux := read_action ax (weighted_sizes hf hn field real first l.andE₁).andE₁
  have uy := read_action ay (weighted_sizes hf hn field real second m.andE₁).andE₁
  exact maps_of_sections (mix := mix) (d := d) (X := X) (q := q) (D := D) (i := i)
    chart transport blocks width pos dim hm hn nz ranks common red field ux uy
    (weighted_has_section ax l.andE₁ l.andE₂) (weighted_has_section ay m.andE₁ m.andE₂)

#print axioms joint_of_ranks

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
