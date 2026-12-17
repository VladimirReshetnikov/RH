import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramCommon

/-! # Supply the mixed trace scan from a common chart at each retained row -/

set_option autoImplicit false
set_option maxHeartbeats 900000
set_option maxRecDepth 15000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {d : TraceDiagram 2} {c : Cut 2} {K : PTm 2} {J u X q D i : PTm n}

def commonRow (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) (u X q D i : PTm n)
    (z : CommonFrame (n+1)) :=
  let p := d.read (var 0) (Syn.shift u)
  let r := (d.output true c K).read (var 0) (Syn.shift u)
  z.build p r (Syn.shift X) (Syn.shift q) (Syn.shift D) (Syn.shift i)

def commonRows (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) (J u X q D i : PTm n)
    (z : CommonFrame (n+1)) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let p := d.read (var 0) (Syn.shift u)
    let r := (d.output true c K).read (var 0) (Syn.shift u)
    let w := z.witness (Syn.shift X) (Syn.shift q) (Syn.shift D) (Syn.shift i)
    p.latticeData true r w ⋏
      p.commonComparison r z (Syn.shift X) (Syn.shift q) (Syn.shift D) (Syn.shift i))

theorem mixed_from_common {z : CommonFrame (n+1)}
    (pos : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      TraceProgram.positive ((d.output true c K).read (var 0) (Syn.shift u))))
    (ord : Γ ⊢[PRAAx] d.orders true c K J u X q D i)
    (rows : Γ ⊢[PRAAx] d.commonRows c K J u X q D i z) :
    Γ ⊢[PRAAx] d.mixedRows c K J u (d.commonRow c K u X q D i z) := by
  refine .allI (.impI ?_)
  have row := rows.allOpen.wk.impE Prf.hyp0
  have data := ord.allOpen.wk.impE Prf.hyp0
  have hn := (pos.allOpen.wk.impE Prf.hyp0).andE₂.andE₂
  have cmp := comparison_of_common (z := z) hn data.andE₁ row.andE₁ row.andE₂
  ipra_rcases data as ⟨order,scale,weights⟩
  exact .andI (.andI order (.andI scale (.andI weights row.andE₁))) cmp

#print axioms mixed_from_common

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
