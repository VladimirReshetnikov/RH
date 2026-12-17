import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramOrder

/-! # Separate the order shared by a scan from the lattice data at each row -/

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {d : TraceDiagram 2} {c : Cut 2} {K : PTm 2} {J u X q D i b : PTm n}

def Witness.withOrder (w : Witness (n+1)) (X q D i : PTm n) :=
  {w with
    dualFrame := Syn.shift X
    dualRows := Syn.shift q
    dualScale := Syn.shift D
    imaginary := Syn.shift i}

def mixedLatticeRows (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) (J u : PTm n) (z : Mixed (n+1)) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (d.output true c K).read (var 0) (Syn.shift u)
    let p := d.read (var 0) (Syn.shift u)
    p.latticeData true r z.toWitness ⋏ p.mixedComparison r z)

def diagonalLatticeRows (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) (J u b : PTm n)
    (z : Diagonal (n+1)) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (d.output false c K).read (var 0) (Syn.shift u)
    let p := d.read (var 0) (Syn.shift u)
    p.latticeData false r z.toWitness ⋏ p.diagonalComparison r z (Syn.shift b))

theorem mixed_from_lattices {z : Mixed (n+1)}
    (ord : Γ ⊢[PRAAx] d.orders true c K J u X q D i)
    (rows : Γ ⊢[PRAAx] d.mixedLatticeRows c K J u z) :
    Γ ⊢[PRAAx] d.mixedRows c K J u {z with toWitness := z.toWitness.withOrder X q D i} := by
  refine .allI (.impI ?_)
  have row := rows.allOpen.wk.impE Prf.hyp0
  have data := ord.allOpen.wk.impE Prf.hyp0
  ipra_rcases data as ⟨order,scale,weights⟩
  exact .andI (.andI order (.andI scale (.andI weights row.andE₁))) row.andE₂

theorem diagonal_from_lattices {z : Diagonal (n+1)}
    (ord : Γ ⊢[PRAAx] d.orders false c K J u X q D i)
    (rows : Γ ⊢[PRAAx] d.diagonalLatticeRows c K J u b z) :
    Γ ⊢[PRAAx] d.diagonalRows c K J u b {z with toWitness := z.toWitness.withOrder X q D i} := by
  refine .allI (.impI ?_)
  have row := rows.allOpen.wk.impE Prf.hyp0
  have data := ord.allOpen.wk.impE Prf.hyp0
  ipra_rcases data as ⟨order,scale,weights⟩
  exact .andI (.andI order (.andI scale (.andI weights row.andE₁))) row.andE₂

#print axioms mixed_from_lattices
#print axioms diagonal_from_lattices

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
