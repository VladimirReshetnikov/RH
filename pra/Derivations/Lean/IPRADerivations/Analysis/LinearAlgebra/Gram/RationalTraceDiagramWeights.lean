import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramRows

/-! # Clear two lift indices by their product in each selected row -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (row col)
open MomentParameters (readField)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def crossWeights (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) :=
  {d with
    left := {d.left with weight := readField K (col K) c.index}
    right := {d.right with weight := readField K (row K) c.index}}

def weights (d : TraceDiagram n) (r : PairRow n) :=
  d.left.weight ≐ r.y.cut.index ⋏ d.right.weight ≐ r.x.cut.index

theorem read_weights (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2) (w u : PTm n) :
    let p := d.crossWeights c K
    let r := ((p.build mix c K).raw c K).read w u
    Γ ⊢[PRAAx] (p.read w u).weights r :=
  .andI (.eqRefl _) (.eqRefl _)

theorem right_clearing {d : TraceDiagram n} {r : PairRow n} (mix : Bool)
    (h : Γ ⊢[PRAAx] d.weights r) :
    Γ ⊢[PRAAx] (d.atRow mix r).clearing ≐ (keys r).right.index*d.right.weight :=
  (congrMul (.eqRefl r.x.cut.index) h.andE₁).eqTrans
    ((mul_comm _ _).eqTrans (congrMul (.eqRefl _) h.andE₂.eqSymm))

#print axioms read_weights
#print axioms right_clearing

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
