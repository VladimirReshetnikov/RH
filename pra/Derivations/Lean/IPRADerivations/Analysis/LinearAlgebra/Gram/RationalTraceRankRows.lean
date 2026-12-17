import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRankPrograms

/-! # Mixed lattice rows requiring only the product conditions for the cut ranks -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 28000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.LatticePair

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rankRows (v : LatticePair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) (J u : PTm n) :=
  let z := v.motions d.g
  let s := z.rankSections d c K
  let p := (s.program z d).prepared c K
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (p.output true c K).read (var 0) (Syn.shift u)
    let t := (d.prepared c K).read (var 0) (Syn.shift u)
    (z.read (var 0) (Syn.shift u)).rankCells t r (inst2 storedMatrix (var 0) (Syn.shift u))
      (inst2 v.positive (var 0) (Syn.shift u)))

theorem select_rows (v : LatticePair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) (J u : PTm n)
    (checks : Γ ⊢[PRAAx] v.rankRows d c K J u) :
    let z := v.motions d.g
    (Γ ⊢[PRAAx] (z.rankSections d c K).rows v d c K J u) := by
  intro z
  let s := z.rankSections d c K
  let p := (s.program z d).prepared c K
  refine .allI (.impI ?_)
  have row := checks.allOpen.wk.impE Prf.hyp0
  obtain ⟨left,right⟩ := z.read_rank_sections d p c K (var 0) (Syn.shift u)
  rw [left,right]
  exact MotionPair.select_cells (v.read_metric true d p c K (var 0) (Syn.shift u)) row

#print axioms select_rows

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.LatticePair
