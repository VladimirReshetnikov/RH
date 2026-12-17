import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceSectionRead

/-! # A representative for both actions on the common test kernel

The tests use the first action. Lift the input through the second
frame, reading the first action on its output. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (zeroMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (matSub)
open RationalSelectedTests (forms)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {U V Z N u h W m L w : PTm n}

theorem common_section
    (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData h)
    (first : Γ ⊢[PRAAx] p.action N h U)
    (act : Γ ⊢[PRAAx] V ≐ z.traceAction (basisTraceGram p.E p.C h) (p.g*h) h (u*h))
    (graph : Γ ⊢[PRAAx] p.weightedGraph z u N h)
    (vol : Γ ⊢[PRAAx] p.weightedVolume z W u m N h L)
    (kill : let b := (p.g+one)*h
            let e := two*h
            let R := forms (p.metric N h) ((p.moving U N h).tests h) b e
            Γ ⊢[PRAAx] matEq (matMul (vcatMat (matSub U V b b) R b e b) Z (b+e) b w)
              (zeroMat (b+e) w) (b+e) w) :
    let b := (p.g+one)*h
    let d := u*h
    ∃ B : PTm n, Γ ⊢[PRAAx] z.reads B Z p.g u h w ⋏
      z.reads (matMul z.motion B d d w) (matMul U Z b b w) p.g u h w := by
  have eq := common_tests hn field first kill
  obtain ⟨B, lift⟩ := read_section Z w act graph vol
  exact ⟨B, FrameModel.section_read (z := z) (g := p.g) (u := u) hn lift.andE₁
    lift.andE₂.andE₁ (matEq_trans lift.andE₂.andE₂ (matEq_symm eq.andE₁))
    eq.andE₂.andE₁ eq.andE₂.andE₂⟩

#print axioms common_section

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
