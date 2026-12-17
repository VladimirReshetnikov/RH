import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSelectedRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeRows

/-! # Two ways to prepare a mixed lattice scan

The weighted scan uses full products with a separate projected rank
bound. A selected scan computes its actions from the section programs
and can switch to shared columns within the scan. Both yield the
same rank test on their respective output tables. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra

inductive MixedSections where
  | weighted
  | selected (sections : SelectedSections)

namespace MixedSections

variable {n : ℕ} {Γ : List (Fm PTm n)}

def program (s : MixedSections) (z : MotionPair 2) (d : TraceDiagram 2) :=
  match s with
  | .weighted => z.graphProgram d
  | .selected a => a.program z d

def rows (s : MixedSections) (v : LatticePair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J u X q D i : PTm n) :=
  match s with
  | .weighted => v.rows d c K J u X q D i
  | .selected a => a.rows v d c K J u

theorem ranked (s : MixedSections) (v : LatticePair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J u X q D i : PTm n) :
    let z := v.motions d.g
    let d' := (z.withTests d c K).limited c K z.u
    let p := (s.program z d').prepared c K
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      TraceProgram.positive ((p.output true c K).read (var 0) (Syn.shift u)))) →
    (Γ ⊢[PRAAx] p.orders true c K J u X q D i) →
    (Γ ⊢[PRAAx] p.similarities true c K J u) →
    (Γ ⊢[PRAAx] p.indexRows true c K J u) →
    (Γ ⊢[PRAAx] s.rows v d' c K J u X q D i) →
    (Γ ⊢[PRAAx] (p.output true c K).rankedTable J u) := by
  cases s with
  | weighted => exact v.ranked d c K J u X q D i
  | selected a => exact a.ranked v d c K J u X q D i

#print axioms ranked

end MixedSections
end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
