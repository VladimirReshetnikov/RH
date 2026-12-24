import IPRADerivations.Analysis.FiniteOperations.FiniteSums.EqualBlockSelection
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridPartition

/-! # Selection on fine words induces selection on residue grids

The quotient of the residue key depends only on the residue
word. Hence the same factor applies to every coarse word in
the inner sum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ResidueGrid

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory sum_scale_model)
open ModelCompleteness (PRAModel)


variable {M : PRAModel} {x : M.V} {F G p : PTm 2} {L q d z c h a : PTm 1}

def selection (M : PRAModel) (x : M.V) (F G p : PTm 2) (L q d z h a : PTm 1) : Prop :=
  ∀ w r, lt w (pw L d) ∈ theory M x → lt r (pw q d) ∈ theory M x →
    let v := WordZip.join L q d w r
    (inst2 G v (var 0) ≐ eqb a (quo (inst2 p r z) h) * inst2 F v (var 0)) ∈ theory M x

theorem selection.grids (pick : selection M x F G p L q d z h a) :
    EqualBlocks.selects M x (grids F) (grids G) p (pw q d) z
      (gridData L q d (var 0)) (gridData L q d (var 0)) h a := by
  intro r hr
  let u := pairT r (pairT (WordZip.params L q d) (var 0 : PTm 1))
  have e := sum_scale_model (M := M) (x := x) (reader G) (reader F) (pw L d) u u
    (eqb a (quo (inst2 p r z) h)) (by
      intro w hw
      ipra_derive [m := pick w r hw hr]
      exact (reader_at G L q d r w (var 0)).eqTrans
        (m.eqTrans (congrMul (.eqRefl _) (reader_at F L q d r w (var 0)).eqSymm)))
  ipra_derive [e]
  exact (grid_at _ _ _ _ _ _).eqTrans (e.eqTrans (congrMul (.eqRefl _) (grid_at _ _ _ _ _ _).eqSymm))

#print axioms selection.grids

end LeanProofs.IPRA.Analysis.ResidueGrid
