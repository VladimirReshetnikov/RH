import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLatticeMotions

/-! # Mixed rank tests with a computed ambient lattice -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.LatticePair

open_ipra

variable {n : ℕ} {Γ : List (Fm PTm n)}

def rows (v : LatticePair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J u X q D i : PTm n) (s : LatticeInputs (n+1)) :=
  let z := v.motions d.g
  let p := (z.weightedProgram d).prepared c K
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (p.output true c K).read (var 0) (Syn.shift u)
    let t := (d.prepared c K).read (var 0) (Syn.shift u)
    (z.read (var 0) (Syn.shift u)).latticeTests t r s (inst2 storedMatrix (var 0) (Syn.shift u))
      (inst2 v.positive (var 0) (Syn.shift u))
      (Syn.shift X) (Syn.shift q) (Syn.shift D) (Syn.shift i))

theorem ranked (v : LatticePair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J u X q D i : PTm n) (s : LatticeInputs (n+1)) :
    let z := v.motions d.g
    let d' := (z.withTests d).limited c K z.u
    let p := (z.weightedProgram d').prepared c K
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      TraceProgram.positive ((p.output true c K).read (var 0) (Syn.shift u)))) →
    (Γ ⊢[PRAAx] p.orders true c K J u X q D i) →
    (Γ ⊢[PRAAx] p.similarities true c K J u) →
    (Γ ⊢[PRAAx] p.indexRows true c K J u) →
    (Γ ⊢[PRAAx] v.rows d' c K J u X q D i s) →
    (Γ ⊢[PRAAx] (p.output true c K).rankedTable J u) := by
  intro z d' p pos ord sims indices checks
  let r := (p.output true c K).read (var 0) (Syn.shift u)
  let m := z.read (var 0) (Syn.shift u)
  refine z.weighted_ranked (z.withTests d) c K J u X q D i (s.attach true m r
    ((d'.prepared c K).read (var 0) (Syn.shift u)) (inst2 storedMatrix (var 0) (Syn.shift u)))
    pos ord (.allI (.impI ?_))
  have row := checks.allOpen.wk.impE Prf.hyp0
  have norm := sims.allOpen.wk.impE Prf.hyp0
  have data := ord.allOpen.wk.impE Prf.hyp0
  have eq := z.read_weighted_program true d' c K (var 0) (Syn.shift u)
  dsimp only [p] at eq data norm
  rw [eq] at data norm
  have good := (pos.allOpen.wk.impE Prf.hyp0).andE₂
  have fit := read_limits (Γ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift)
    (z.withTests d) p true c K z.u (var 0) (Syn.shift u)
  exact MotionPair.weighted_tests (v.read_metric true d p c K (var 0) (Syn.shift u))
    (v.read_chart true d p c K (var 0) (Syn.shift u))
    (v.read_transport true d p c K (var 0) (Syn.shift u)) (v.read_size d (var 0) (Syn.shift u))
    good.andE₁ good.andE₂ data.andE₁ norm fit (z.read_tests true d p c K (var 0) (Syn.shift u))
    (indices.allOpen.wk.impE Prf.hyp0) row

#print axioms ranked

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.LatticePair
