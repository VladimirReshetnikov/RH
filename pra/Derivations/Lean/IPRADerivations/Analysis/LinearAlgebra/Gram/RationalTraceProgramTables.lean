import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceMixedChecks
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSameChecks

/-! # Certify both filtered trace tables from their geometric data

The frame and lift witnesses can refer to the bound row. The numerical
hypotheses come from the shared input and do not need row witnesses. -/

set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open MomentParameters (rowValues)
open RationalMatrixFamilies.PairScan (parameters)

variable {n : ℕ} {Γ : List (Fm PTm n)} {s : MomentParameters n} {H : PTm n}

def mixedRows (p : TraceProgram 2) (c : Cut 2) (K : PTm 2) (J u : PTm n) (z : Lifts (n+1)) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let q := (p.source c K).read (var 0) (Syn.shift u)
    q.mixed ((p.raw c K).read (var 0) (Syn.shift u)) z)

def diagonalRows (p : TraceProgram 2) (c : Cut 2) (K : PTm 2) (J u base : PTm n)
    (z : DiagonalFrames (n+1)) :=
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let q := (p.source c K).read (var 0) (Syn.shift u)
    q.diagonal ((p.raw c K).read (var 0) (Syn.shift u)) z (Syn.shift base))

theorem ranked_table (p : TraceProgram 2) (c : Cut 2) (K : PTm 2)
    (J M B l y v cfg x : PTm n) (z : Lifts (n+1)) (h : Γ ⊢[PRAAx] s.ready H) :
    let u := parameters M B H s.m l y v cfg (rowValues s.k s.f s.level s.N x)
    (Γ ⊢[PRAAx] p.mixedRows c K J u z) → (Γ ⊢[PRAAx] (p.raw c K).rankedTable J u) := by
  intro u rows
  have pos := p.positive_row c K J M B l y v cfg x h
  refine .allI (.impI ?_)
  rw [read_raw]
  exact ranked_of_mixed (pos.allOpen.wk.impE Prf.hyp0) (rows.allOpen.wk.impE Prf.hyp0)

theorem same_table (p : TraceProgram 2) (c : Cut 2) (K : PTm 2)
    (J M B l y v cfg x q : PTm n) (z : DiagonalFrames (n+1))
    (h : Γ ⊢[PRAAx] s.ready H) :
    let u := parameters M B H s.m l y v cfg (rowValues s.k s.f s.level s.N x)
    (Γ ⊢[PRAAx] p.diagonalRows c K J u q z) →
    (Γ ⊢[PRAAx] (p.raw c K).sameTable J u (pw q s.f)) := by
  intro u rows
  have pos := p.positive_row c K J M B l y v cfg x h
  refine .allI (.impI ?_)
  rw [read_raw]
  have data := (MomentParameters.scan_diagonal (Γ := Γ) s c K (p.raw c K)
    J M B H l y v cfg x).allOpen.wk.impE Prf.hyp0
  rw [fill_raw] at data
  rw [show Syn.shift (pw q s.f) = pw (Syn.shift q) (Syn.shift s.f) by simp [Syn.shift]]
  exact same_of_diagonal (q := Syn.shift q) (f := Syn.shift s.f)
    (pos.allOpen.wk.impE Prf.hyp0) data.andE₁.andE₂.andE₁ (rows.allOpen.wk.impE Prf.hyp0)

#print axioms ranked_table
#print axioms same_table

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
