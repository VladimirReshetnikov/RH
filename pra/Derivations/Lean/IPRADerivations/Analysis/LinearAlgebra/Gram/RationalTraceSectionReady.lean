import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionCodes

/-! # Inputs from one side of a mixed comparison

The selected section determines the action and the graph lift.
Both the weighted construction and the complementary construction
supply the same four facts at the source index. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 26000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalIntegralBlocks (integerRect)
open RationalMetricGraph (unitTop)
open RationalStarAlgebraTraceForm (basisTraceGram)
open TraceDiagram (onSection)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {l : TraceLift n} {x : CutData n} {s : FrameInput n} {c : TraceLift.Corrections n}
variable {u V O N f J i X : PTm n}

def sectionReady (p : TraceProgram n) (Γ : List (Fm PTm n)) (l : TraceLift n) (x : CutData n)
    (z : FrameModel n) (V O u N f X τ : PTm n) : Prop :=
  let h := two*f
  let U := z.sectionAction p.g u h V
  let y := onSection l z V p.g X u h
  z.hasSection Γ U p.g u h ∧
    (Γ ⊢[PRAAx] le (z.imageRank p.g u h X) (two*x.rank*f)) ∧
    ∃ c : TraceLift.Corrections n, Γ ⊢[PRAAx] p.action N h U ⋏
      y.checks x (p.moving U N h) c (p.metric N h) (p.joint h)
        O (p.blocks*h) p.width τ p.clearing N f

theorem weighted_ready (hf : Γ ⊢[PRAAx] le one f) (hn : Γ ⊢[PRAAx] le one N)
    (field : Γ ⊢[PRAAx] p.fieldData (two*f))
    (pow : Γ ⊢[PRAAx] unitTop p.E (two*f))
    (real : Γ ⊢[PRAAx] p.realData N f J i)
    (ib : Γ ⊢[PRAAx] integerRect s.columns (u*(two*f)) s.width)
    (clear : Γ ⊢[PRAAx] p.clearing ≐ x.index*l.weight)
    (fit : Γ ⊢[PRAAx] l.fits (u*(two*f)) (two*x.rank*f))
    (room : Γ ⊢[PRAAx] le (z.imageRank p.g u (two*f) X) (two*x.rank*f)) :
    let h := two*f
    let U := z.sectionAction p.g u h V
    let T := basisTraceGram p.E p.C h
    (Γ ⊢[PRAAx] le one l.scale ⋏
      pw l.scale two ≐ pw ((p.moving U N h).discriminant h) (p.g+one)) →
    (Γ ⊢[PRAAx] V ≐ z.traceHead T (p.g*h) h (u*h)) →
    (Γ ⊢[PRAAx] p.graphTests l x c z s U O u N f X) →
    p.sectionReady Γ l x z V O u N f X (s.index (u*h)) := by
  intro h U T scale code ok
  have data := graph_checks hf hn field pow real ib scale clear fit ok
  have hh := Common.one_le_mul _ _ Common.one_le_two hf
  have vol := weighted_section hh hn field pow ib scale.andE₂ ok.andE₁
  have act := z.sectionAction_congr p.g u h code
  refine ⟨weighted_has_section (z := z) act data.andE₁ vol.andE₂, room, c, .andI data.andE₂.andE₁ ?_⟩
  unfold onSection
  apply TraceLift.graph_checks_congr code
  exact data.andE₂.andE₂

#print axioms weighted_ready

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
