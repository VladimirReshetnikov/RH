import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceRankCells
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSelectedRows

/-! # Compute the section programs for both addresses of a retained pair -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 27000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair

open_ipra
open RationalStarAlgebraTraceForm (basisTraceGram subst_basisTraceGram)

variable {n : ℕ}

def rankSections (z : MotionPair 2) (d : TraceDiagram 2) (c : Cut 2) (K : PTm 2) :
    SelectedSections :=
  let t := d.prepared c K
  let x := d.inputs c K
  let h := two*x.f
  let T := basisTraceGram t.E t.C h
  let sectionAt := fun X r => (z.integralModel X h zero).byRank T d.g z.u h r
  ⟨sectionAt z.X x.left.rank, sectionAt z.Y x.right.rank⟩

theorem read_rank_sections (z : MotionPair 2) (d t : TraceDiagram 2) (c : Cut 2)
    (K : PTm 2) (w u : PTm n) :
    let s := z.rankSections d c K
    let a := z.read w u
    let r := (t.output true c K).read w u
    let b := (d.prepared c K).read w u
    let h := two*r.f
    let T := basisTraceGram b.E b.C h
    inst2 s.left w u = (a.sourceModel a.X h).byRank T b.g a.u h r.x.cut.rank ∧
    inst2 s.right w u = (a.sourceModel a.Y h).byRank T b.g a.u h r.y.cut.rank := by
  intro s a r b h T
  have dim : inst2 (two*(d.inputs c K).f) w u = h := by
    change inst2 (two*(d.inputs c K).f) w u = two*inst2 (d.inputs c K).f w u
    simp [inst2,two,one]
  have gram : inst2 (basisTraceGram (d.prepared c K).E (d.prepared c K).C
      (two*(d.inputs c K).f)) w u = T := by
    unfold T
    rw [←dim]
    simp only [b,TraceDiagram.read,inst2,subst_basisTraceGram]
  simp only [s,rankSections,FrameModel.read_byRank,read_integral_model,gram,dim]
  exact ⟨rfl,rfl⟩

#print axioms read_rank_sections

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceDiagram.MotionPair
