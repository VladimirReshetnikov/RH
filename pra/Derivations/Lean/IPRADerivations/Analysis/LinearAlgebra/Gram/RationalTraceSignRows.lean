import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSignCells
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSearchRows
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPairContributions

/-! # Pass from sign cancellation to the scalar tests throughout a mixed scan

Use the two actual amplitude matrices at the indices of the filtered
pair. All order, scale and index inputs are shared with the cut search. -/

set_option autoImplicit false
set_option maxHeartbeats 1750000
set_option maxRecDepth 34000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.LatticePair

open_ipra
open LeanProofs.IPRA.Foundations.FilteredTriples (row col)
open RationalMatrixFamilies.PairScan (contribution nonzeroRows)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def signRows (v : LatticePair 2) (d : TraceDiagram 2) (c : Cut 2) (K F : PTm 2)
    (J u y m : PTm n) :=
  let z := v.motions d.g
  let s := z.rankSections d c K
  let p := (s.program z d).prepared c K
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (p.output true c K).read (var 0) (Syn.shift u)
    let t := (d.prepared c K).read (var 0) (Syn.shift u)
    let term := fun side => contribution F K side (var 0) (Syn.shift u) (Syn.shift y)
    (z.read (var 0) (Syn.shift u)).signCells t r (inst2 v.positive (var 0) (Syn.shift u))
      (term (row K)) (term (col K)) (Syn.shift m))

theorem search_of_sign_rows (v : LatticePair 2) (d : TraceDiagram 2) (c : Cut 2) (K F : PTm 2)
    (J u y m X q D i : PTm n) :
    let z := v.motions d.g
    let d' := (z.withTests d c K).limited c K z.u
    let s := z.rankSections d' c K
    let p := (s.program z d').prepared c K
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      TraceProgram.positive ((p.output true c K).read (var 0) (Syn.shift u)))) →
    (Γ ⊢[PRAAx] p.orders true c K J u X q D i) →
    (Γ ⊢[PRAAx] p.similarities true c K J u) →
    (Γ ⊢[PRAAx] p.indexRows true c K J u) →
    (Γ ⊢[PRAAx] nonzeroRows F K J u y m) →
    (Γ ⊢[PRAAx] v.signRows d' c K F J u y m) →
    (Γ ⊢[PRAAx] v.searchRows d' c K J u) := by
  intro z d' s p pos ord sims indices kept checks
  refine .allI (.impI ?_)
  have signs := checks.allOpen.wk.impE Prf.hyp0
  have nz := kept.allOpen.wk.impE Prf.hyp0
  have norm := sims.allOpen.wk.impE Prf.hyp0
  have data := ord.allOpen.wk.impE Prf.hyp0
  have good := pos.allOpen.wk.impE Prf.hyp0
  have fit := read_limits (Γ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift)
    (z.withTests d c K) p true c K z.u (var 0) (Syn.shift u)
  have installed : p.read (var 0) (Syn.shift u) = _ :=
    z.read_selected d' s.left s.right c K (var 0) (Syn.shift u)
  rw [installed] at data norm
  exact MotionPair.search_of_signs (inst2 s.left (var 0) (Syn.shift u))
    (inst2 s.right (var 0) (Syn.shift u))
    (v.read_metric true d p c K (var 0) (Syn.shift u))
    (v.read_chart true d p c K (var 0) (Syn.shift u))
    (v.read_transport true d p c K (var 0) (Syn.shift u)) (v.read_size d (var 0) (Syn.shift u))
    (z.read_tests true d p c K (var 0) (Syn.shift u)) good fit
    (indices.allOpen.wk.impE Prf.hyp0) norm nz signs data

#print axioms search_of_sign_rows

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.LatticePair
