import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramMixed
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceDiagramDiagonal
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceProgramTables

/-! # Certify retained pairs from the two original lift presentations -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram

open_ipra
open MomentParameters (rowValues)
open RationalMatrixFamilies.PairScan (parameters)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s : MomentParameters n} {H : PTm n}

def output (d : TraceDiagram 2) (mix : Bool) (c : Cut 2) (K : PTm 2) :=
  (d.build mix c K).raw c K

def mixedRows (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) (J u : PTm n) (z : Mixed (n+1)) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (d.output true c K).read (var 0) (Syn.shift u)
    (d.read (var 0) (Syn.shift u)).mixed r z)

def diagonalRows (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) (J u q : PTm n)
    (z : Diagonal (n+1)) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (d.output false c K).read (var 0) (Syn.shift u)
    (d.read (var 0) (Syn.shift u)).diagonal r z (Syn.shift q))

theorem ranked_table (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J M B l y v cfg x : PTm n) (z : Mixed (n+1)) (h : Γ ⊢[PRAAx] s.ready H) :
    let u := parameters M B H s.m l y v cfg (rowValues s.k s.f s.level s.N x)
    (Γ ⊢[PRAAx] d.mixedRows c K J u z) → (Γ ⊢[PRAAx] (d.output true c K).rankedTable J u) := by
  intro u rows
  let p := d.build true c K
  let t := d.read (var 0) (Syn.shift u)
  let r := (p.raw c K).read (var 0) (Syn.shift u)
  have pos := p.positive_row c K J M B l y v cfg x h
  refine p.ranked_table c K J M B l y v cfg x (t.matrices r z) h (.allI (.impI ?_))
  rw [d.read_source true c K]
  exact mixed_checks (pos.allOpen.wk.impE Prf.hyp0) (rows.allOpen.wk.impE Prf.hyp0)

theorem same_table (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J M B l y v cfg x q : PTm n) (z : Diagonal (n+1)) (h : Γ ⊢[PRAAx] s.ready H) :
    let u := parameters M B H s.m l y v cfg (rowValues s.k s.f s.level s.N x)
    (Γ ⊢[PRAAx] d.diagonalRows c K J u q z) →
    (Γ ⊢[PRAAx] (d.output false c K).sameTable J u (pw q s.f)) := by
  intro u rows
  let p := d.build false c K
  let t := d.read (var 0) (Syn.shift u)
  let r := (p.raw c K).read (var 0) (Syn.shift u)
  have pos := p.positive_row c K J M B l y v cfg x h
  refine p.same_table c K J M B l y v cfg x q (t.indices r z (Syn.shift q)) h (.allI (.impI ?_))
  rw [d.read_source false c K]
  exact diagonal_checks (pos.allOpen.wk.impE Prf.hyp0) (rows.allOpen.wk.impE Prf.hyp0)

#print axioms ranked_table
#print axioms same_table

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram
