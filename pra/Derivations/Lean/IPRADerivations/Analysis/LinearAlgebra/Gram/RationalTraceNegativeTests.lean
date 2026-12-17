import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceNegativeTransport
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceWeightedLift
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualLift
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTestCoordinate

/-! # Integral representatives for the two moving tests on a weighted graph

Read the scaled negative row on the two exchanged matrices. In the
transported chart their last rows are the moved and original negative
coordinates, respectively. -/

set_option autoImplicit false
set_option maxHeartbeats 980000
set_option maxRecDepth 21000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants

open_ipra
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalBlockMatrices (vcatMat)
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalDivision (rationalEq_refl)
open RationalIntegralBlocks (integerRect integer_rect_of_matEq)
open RationalIntegralPlane (positiveAction coordinates transported_negative)
open RationalLocalInversion (scaleMat scaleMat_mul_right scaleMat_congr_matEq)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (subst_metricGram)
open RationalMetricGraph (reader last_coordinate)
open RationalSelectedTests (forms readRows readError)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {z : FrameModel n} {N g h u X P A b k d : PTm n}

namespace FrameModel

def scaledReader (g h N : PTm n) :=
  scaleMat (natCode N) (reader (g*h) h) h ((g+one)*h)

def testValues (z : FrameModel n) (g u h N : PTm n) :=
  readRows (scaledReader g h N) (z.projected (g*h) h (u*h)) (z.reversed (g*h) h (u*h))
    h ((g+one)*h) (u*h)

private theorem scaled_last {Y W : PTm n} (dim : Γ ⊢[PRAAx] b ≐ k+h)
    (ok : Γ ⊢[PRAAx] integerRect (scaleMat (natCode N) Y h d) h d) :
    Γ ⊢[PRAAx] integerRect (matMul (scaleMat (natCode N) (reader k h) h b)
      (vcatMat W Y k h d) h b d) h d := by
  have last := last_coordinate dim (matEq_refl (vcatMat W Y k h d) b d)
  exact integer_rect_of_matEq (wellFormedRect_matMul _ _ _ _ _)
    (matEq_trans (scaleMat_mul_right _ _ _ _ _ _)
      (scaleMat_congr_matEq (rationalEq_refl _) last)) ok

theorem integral_readers
    (chart : z.chart = coordinates P N g z.blocks h)
    (motion : z.motion = matMul (positiveAction A N g z.blocks h) X (u*h) (u*h) (u*h))
    (pos : Γ ⊢[PRAAx] le one g) (size : Γ ⊢[PRAAx] u ≐ g+one+(z.blocks+z.blocks))
    (hn : Γ ⊢[PRAAx] le one N) (ix : Γ ⊢[PRAAx] integerRect X (u*h) (u*h)) :
    let R := scaledReader g h N
    let S := z.projected (g*h) h (u*h)
    let T := z.reversed (g*h) h (u*h)
    Γ ⊢[PRAAx] integerRect (matMul R S h ((g+one)*h) (u*h)) h (u*h) ⋏
      integerRect (matMul R T h ((g+one)*h) (u*h)) h (u*h) := by
  intro R S T
  have neg := transported_negative P A pos size hn ix
  dsimp only at neg
  rw [← chart,← motion] at neg
  have dim : Γ ⊢[PRAAx] (g+one)*h ≐ g*h+h := by ipra_ring
  exact .andI (scaled_last dim neg.andE₁) (scaled_last dim neg.andE₂)

end FrameModel

namespace TraceProgram

variable {p : TraceProgram n} {U : PTm n}

theorem graph_tests (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData h)
    (chart : z.chart = coordinates P N p.g z.blocks h)
    (motion : z.motion = matMul (positiveAction A N p.g z.blocks h) X (u*h) (u*h) (u*h))
    (pos : Γ ⊢[PRAAx] le one p.g) (size : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks))
    (ix : Γ ⊢[PRAAx] integerRect X (u*h) (u*h))
    (act : Γ ⊢[PRAAx] U ≐ z.traceAction (basisTraceGram p.E p.C h) (p.g*h) h (u*h))
    (graph : Γ ⊢[PRAAx] p.weightedGraph z u N h) :
    let b := (p.g+one)*h
    let d := u*h
    let a := (z.blocks+z.blocks)*h
    let H := p.metric N h
    let R := z.testValues p.g u h N
    let E := forms H ((p.moving U N h).tests h) b (two*h)
    let K := readError (FrameModel.scaledReader p.g h N)
      (z.traceResidual (basisTraceGram p.E p.C h) H (p.g*h) h d) h b a
    Γ ⊢[PRAAx] integerRect R (two*h) d ⋏
      matEq (matMul E (z.projected (p.g*h) h d) (two*h) b d)
        (matAdd R (matMul K (z.constraints (p.g*h) h d) (two*h) a d) (two*h) d) (two*h) d := by
  intro b d a H R E K
  have dim : Γ ⊢[PRAAx] b ≐ p.g*h+h := by unfold b; ipra_ring
  have rows : Γ ⊢[PRAAx] a ≐ z.blocks*h+z.blocks*h := by unfold a; ipra_ring
  have motionU : Γ ⊢[PRAAx] p.action N h U := by
    apply read_action act
    refine .andI graph.andE₂ ?_
    ipra_rw [dim] using [subst_matEq,subst_metricGram]
    exact graph.andE₁.andE₁
  have facts := of_action hn field motionU
  have readers := FrameModel.integral_readers chart motion pos size hn ix
  let K₀ := z.traceResidual (basisTraceGram p.E p.C h) H (p.g*h) h d
  have eq : Γ ⊢[PRAAx] matEq (matMul U (z.projected (p.g*h) h d) b b d)
      (matAdd (z.reversed (p.g*h) h d) (matMul K₀ (z.constraints (p.g*h) h d) b a d) b d) b d := by
    ipra_rw [act,dim,rows] using [subst_matEq,subst_matMul,subst_matAdd]
    exact graph.andE₁.andE₂
  exact (p.moving U N h).lifted_rows (.eqRefl _) (.eqRefl _) facts.andE₁ facts.andE₂.andE₁
    eq readers.andE₁ readers.andE₂

#print axioms graph_tests

end TraceProgram

end LeanProofs.IPRA.Analysis.PairedDiscriminants
