import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagram

/-! # Recover the lift inputs from the selected terms of a normalized row -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (row col)
open MomentParameters (readField shared)

variable {n : ℕ}

def inputs (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) : TraceInputs 2 :=
  let data := fun i weight =>
    CutData.mk (readField K i c.rank) (readField K i c.term) (readField K i c.minor)
      (readField K i c.index) weight
  ⟨data (row K) d.left.weight, data (col K) d.right.weight,
    fstT (sndT shared), sndT (sndT shared), sndT (fstT shared)⟩

def build (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2) :=
  d.program mix (d.inputs c K)

def keys (r : PairRow n) : TraceInputs n :=
  let data := fun x : Cut n => CutData.mk x.rank x.term x.minor x.index x.weight
  ⟨data r.x.cut, data r.y.cut, r.M, r.N, r.f⟩

def atRow (d : TraceDiagram n) (mix : Bool) (r : PairRow n) :=
  d.program mix (keys r)

theorem read_source (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2) (w u : PTm n) :
    let p := d.build mix c K
    (p.source c K).read w u = (d.read w u).atRow mix ((p.raw c K).read w u) := by
  intro p
  have fixed : p.source c K = p := rfl
  have same : keys ((p.raw c K).read w u) = (d.inputs c K).read w u := rfl
  rw [fixed,atRow,same]
  exact d.read_program mix _ w u

#print axioms read_source

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
