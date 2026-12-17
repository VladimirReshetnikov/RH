import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceNegativeTests
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceLiftResidual

/-! # Read the test values on the original kernel after cutting the columns -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram

open_ipra
open RationalBlockTriangular (matAdd matAdd_congr_matEq)
open RationalInnerInverse (agrees agreement_of_adjustment subst_agrees)
open RationalIntegralBlocks (integerRect subst_integerRect)
open RationalIntegralPlane (positiveAction coordinates)
open RationalMatrixAlgebra
open RationalSelectedTests (forms)
open RationalStarAlgebraTraceForm (basisTraceGram)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p : TraceProgram n} {z : FrameModel n} {l : TraceLift n}
variable {U N f u X P A : PTm n}

theorem restricted_test (hn : Γ ⊢[PRAAx] le one N) (field : Γ ⊢[PRAAx] p.fieldData (two*f))
    (chart : z.chart = coordinates P N p.g z.blocks (two*f))
    (motion : let h := two*f
              z.motion = matMul (positiveAction A N p.g z.blocks h) X (u*h) (u*h) (u*h))
    (pos : Γ ⊢[PRAAx] le one p.g) (size : Γ ⊢[PRAAx] u ≐ p.g+one+(z.blocks+z.blocks))
    (ix : Γ ⊢[PRAAx] integerRect X (u*(two*f)) (u*(two*f)))
    (act : let h := two*f
           Γ ⊢[PRAAx] U ≐ z.traceAction (basisTraceGram p.E p.C h) (p.g*h) h (u*h))
    (graph : Γ ⊢[PRAAx] p.weightedGraph z u N (two*f))
    (width : Γ ⊢[PRAAx] l.m+l.k ≐ u*(two*f))
    (values : Γ ⊢[PRAAx] l.R ≐ z.testValues p.g u (two*f) N) :
    let h := two*f
    let b := (p.g+one)*h
    let e := two*h
    let y := l.fromWeighted z (basisTraceGram p.E p.C h) p.g u h
    let E := forms (p.metric N h) ((p.moving U N h).tests h) b e
    Γ ⊢[PRAAx] integerRect l.R e (l.m+l.k) ⋏
      agrees (matMul E (y.image b) e b (l.m+l.k)) l.R y.kernel e y.a (l.m+l.k) := by
  intro h b e y E
  have rows := graph_tests hn field chart motion pos size ix act graph
  have maps := l.weighted_maps z (basisTraceGram p.E p.C h) p.g u h width
  have eq := matEq_trans (matMul_congr_right E e b (u*h) (matEq_symm maps.andE₁))
    (matEq_trans rows.andE₂ (matAdd_congr_matEq (matEq_refl _ _ _)
      (matMul_congr_right _ _ _ _ maps.andE₂)))
  ipra_rw [values,width] using [subst_integerRect,subst_agrees,subst_matMul]
  exact .andI rows.andE₁ (agreement_of_adjustment eq)

#print axioms restricted_test

end LeanProofs.IPRA.Analysis.PairedDiscriminants.TraceProgram
