import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalKernelAgreement
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceNegativeTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneProgram

/-! # Integral tests on a graph with an arbitrary section

Only the action and its equation modulo the two constraints enter
the test comparison. In particular a singular full frame product
does not interfere with reading the two integral rows. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalInnerInverse (agrees agreement_of_adjustment)
open RationalIntegralBlocks (integerRect)
open RationalIntegralPlane
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram)
open RationalSelectedTests (forms)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p : TraceProgram n} {z : FrameModel n}
variable {U K N h u X P A V I M : PTm n}

theorem action_tests (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData h)
    (act : Γ ⊢[PRAAx] p.action N h U) :
    let b := (p.g+one)*h
    let d := u*h
    let k := p.g*h
    let a := z.blocks*h+z.blocks*h
    let D := z.projected k h d
    let R := z.constraints k h d
    let E := forms (p.metric N h) ((p.moving U N h).tests h) b (two*h)
    let W := FrameModel.scaledReader p.g h N
    (Γ ⊢[PRAAx] integerRect (matMul W D h b d) h d ⋏
      integerRect (matMul W (z.reversed k h d) h b d) h d) →
    (Γ ⊢[PRAAx] matEq (matMul U D (k+h) (k+h) d)
      (matAdd (z.reversed k h d) (matMul K R (k+h) a d) (k+h) d) (k+h) d) →
    (Γ ⊢[PRAAx] integerRect (z.testValues p.g u h N) (two*h) d ⋏
      agrees (matMul E D (two*h) b d) (z.testValues p.g u h N) R (two*h) a d) := by
  intro b d k a D R E W readers graph
  have dim : Γ ⊢[PRAAx] b ≐ k+h := by unfold b k; ipra_ring
  have eq : Γ ⊢[PRAAx] matEq (matMul U D b b d)
      (matAdd (z.reversed k h d) (matMul K R b a d) b d) b d := by
    ipra_rw [dim] using [subst_matEq,subst_matMul,subst_matAdd]
    exact graph
  have facts := of_action hn field act
  have rows := (p.moving U N h).lifted_rows (.eqRefl _) (.eqRefl _) facts.andE₁ facts.andE₂.andE₁
    eq readers.andE₁ readers.andE₂
  exact .andI rows.andE₁ (agreement_of_adjustment rows.andE₂)

theorem plane_tests (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData h)
    (chart : z.chart = coordinates P N p.g z.blocks h)
    (motion : z.motion = matMul (positiveAction A N p.g z.blocks h) X (u*h) (u*h) (u*h))
    (pos : Γ ⊢[PRAAx] le one p.g) (size : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks))
    (ix : Γ ⊢[PRAAx] integerRect X (u*h) (u*h))
    (sim : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a one one h P)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u h z.motion) :
    let T := basisTraceGram p.E p.C h
    let G := traceForm T (lattice N p.g z.blocks h) u h
    let U := planeAction P N p.g z.blocks u h z.motion V
    let b := (p.g+one)*h
    let d := u*h
    let k := p.g*h
    let a := z.blocks*h+z.blocks*h
    let E := forms (p.metric N h) ((p.moving U N h).tests h) b (two*h)
    (Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) →
    (Γ ⊢[PRAAx] matEq (metricGram G z.motion d d) G d d) →
    (Γ ⊢[PRAAx] planeBound P N T p.g z.blocks u h z.motion V I M) →
    (Γ ⊢[PRAAx] integerRect (z.testValues p.g u h N) (two*h) d ⋏
      agrees (matMul E (z.projected k h d) (two*h) b d) (z.testValues p.g u h N)
        (z.constraints k h d) (two*h) a d) := by
  intro T G U b d k a E norm iso bound
  have st := basisTraceGram_symmetric _ _ _ _ field.andE₂.andE₁
  have nt := symmetric_positive_nonzero T h st field.andE₂.andE₂.andE₂.andE₂
  have map := plane_map field.andE₁.andE₁ pos size st nt hn norm sim lin bound iso
  have act := plane_action field hn pos size sim lin norm iso bound
  have readers := FrameModel.integral_readers chart motion pos size hn ix
  have eq := map.andE₁.andE₂
  rw [← chart] at eq
  exact action_tests (z := z) (u := u) hn field act readers eq

#print axioms action_tests
#print axioms plane_tests

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
