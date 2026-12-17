import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedMotions

/-! # The ranked table for the weighted mixed scan

Read the trace matrix from the same stored field as the prepared
diagram. At each selected row the width bound, scale and order
therefore apply to the matrices installed by the weighted program.
-/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair

open_ipra
open MomentParameters (shared)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def weightedProgram (z : MotionPair 2) (d : TraceDiagram 2) :=
  z.installWeighted d.storedOrder (two*sndT (fstT shared))

theorem prepare_weighted (z : MotionPair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) :
    (z.weightedProgram d).prepared c K =
      z.installWeighted (d.prepared c K) (two*sndT (fstT shared)) := by
  simp only [weightedProgram,installWeighted,prepared,crossWeights,storedOrder,withScale,
    withWeighted,TraceLift.fromWeighted,TraceLift.slice]

theorem read_weighted_program (z : MotionPair 2) (mix : Bool) (d : TraceDiagram 2) (c : Cut 2)
    (K : PTm 2) (w u : PTm n) :
    let p := (z.weightedProgram d).prepared c K
    let r := (p.output mix c K).read w u
    p.read w u = (z.read w u).installWeighted ((d.prepared c K).read w u) (two*r.f) := by
  intro p r
  unfold p
  rw [prepare_weighted,read_install_weighted]
  apply congrArg ((z.read w u).installWeighted ((d.prepared c K).read w u))
  change inst2 (two*sndT (fstT shared)) w u = two*inst2 (sndT (fstT shared)) w u
  simp [inst2,two,one]

def weightedRows (z : MotionPair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J u X q D i : PTm n) (s : Attachments (n+1)) :=
  let p := (z.weightedProgram d).prepared c K
  Fm.all (lt (var 0) (Syn.shift J) ⟶
    let r := (p.output true c K).read (var 0) (Syn.shift u)
    let t := (d.prepared c K).read (var 0) (Syn.shift u)
    (z.read (var 0) (Syn.shift u)).weightedTests t r s
      (Syn.shift X) (Syn.shift q) (Syn.shift D) (Syn.shift i))

theorem weighted_ranked (z : MotionPair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2)
    (J u X q D i : PTm n) (s : Attachments (n+1)) :
    let d' := d.limited c K z.u
    let p := (z.weightedProgram d').prepared c K
    (Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift J) ⟶
      TraceProgram.positive ((p.output true c K).read (var 0) (Syn.shift u)))) →
    (Γ ⊢[PRAAx] p.orders true c K J u X q D i) →
    (Γ ⊢[PRAAx] z.weightedRows d' c K J u X q D i s) →
    (Γ ⊢[PRAAx] (p.output true c K).rankedTable J u) := by
  intro d' p pos ord checks
  refine .allI (.impI ?_)
  have row := checks.allOpen.wk.impE Prf.hyp0
  have good := pos.allOpen.wk.impE Prf.hyp0
  have data := ord.allOpen.wk.impE Prf.hyp0
  have fit := read_limits (Γ := lt (var 0) (Syn.shift J) :: Γ.map Fm.shift)
    d p true c K z.u (var 0) (Syn.shift u)
  have eq := z.read_weighted_program true d' c K (var 0) (Syn.shift u)
  unfold output
  rw [TraceProgram.read_raw,read_source]
  dsimp only [p] at eq data ⊢
  rw [eq] at data ⊢
  exact TraceProgram.ranked_of_mixed good (transported_mixed good fit row data)

#print axioms read_weighted_program
#print axioms weighted_ranked

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
