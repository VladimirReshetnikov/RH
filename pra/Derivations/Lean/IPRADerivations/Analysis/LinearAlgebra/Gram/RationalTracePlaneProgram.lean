import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTracePlaneAction
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalTraceProgramAction

/-! # Using the action of a plane lift in a trace program

The induced action agrees as a rational matrix with every solution
of the graph equations. Two such actions need not have equal codes. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 18000

namespace LeanProofs.IPRA.Analysis

open_ipra
open GaussianRationalSyntheticBounds (natCode)
open RationalBlockAlgebraDeterminant (isBlockAlgMat)
open RationalIntegralPlane (planeBound planeAction coordinates lattice plane_map)
open RationalLocalInversion (scaleMat)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (metricGram subst_metricGram)
open RationalMetricGraph (represents independent)
open RationalStarAlgebraTraceForm (basisTraceGram basisTraceGram_symmetric traceForm)
open RationalSymmetricFactorization (symmetric_positive_nonzero)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T P N g s u h X V I M : PTm n}

theorem RationalIntegralPlane.plane_agreement {H G U K : PTm n}
    (bound : Γ ⊢[PRAAx] planeBound P N T g s u h X V I M) :
    let d := u*h
    let p := g*h
    let r := s*h
    let x := coordinates P N g s h
    let y := x.compose X p h d r
    let A := x.exchangeWith y p h d
    let B := y.exchangeWith x p h d
    (Γ ⊢[PRAAx] represents G H U K A B (x.system y r r d) (p+h) d (r+r)) →
    (Γ ⊢[PRAAx] matEq U (planeAction P N g s u h X V) (p+h) (p+h)) := by
  intro d p r x y A B graph
  exact independent graph (matEq_refl (matMul A V (p+h) d (p+h)) _ _)
    bound.andE₂.andE₁ bound.andE₂.andE₂.andE₁

namespace PairedDiscriminants.TraceProgram

theorem plane_action {p : TraceProgram n}
    (field : Γ ⊢[PRAAx] p.fieldData h)
    (hn : Γ ⊢[PRAAx] le one N)
    (pos : Γ ⊢[PRAAx] le one p.g) (dim : Γ ⊢[PRAAx] u ≐ p.g+one+(s+s))
    (sim : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a one one h P)
    (lin : Γ ⊢[PRAAx] isBlockAlgMat p.E p.a u u h X) :
    let T := basisTraceGram p.E p.C h
    let G := traceForm T (lattice N p.g s h) u h
    (Γ ⊢[PRAAx] matEq (metricGram T P h h) (scaleMat (natCode N) T h h) h h) →
    (Γ ⊢[PRAAx] matEq (metricGram G X (u*h) (u*h)) G (u*h) (u*h)) →
    (Γ ⊢[PRAAx] planeBound P N T p.g s u h X V I M) →
    (Γ ⊢[PRAAx] p.action N h (planeAction P N p.g s u h X V)) := by
  intro T G norm iso bound
  have st := basisTraceGram_symmetric _ _ _ _ field.andE₂.andE₁
  have nt := symmetric_positive_nonzero T h st field.andE₂.andE₂.andE₂.andE₂
  have map := plane_map field.andE₁.andE₁ pos dim st nt hn norm sim lin bound iso
  have size : Γ ⊢[PRAAx] (p.g+one)*h ≐ p.g*h+h := by ipra_ring
  refine .andI map.andE₂ ?_
  ipra_rw [size] using [subst_matEq,subst_metricGram]
  exact map.andE₁.andE₁

#print axioms RationalIntegralPlane.plane_agreement
#print axioms plane_action

end PairedDiscriminants.TraceProgram
end LeanProofs.IPRA.Analysis
