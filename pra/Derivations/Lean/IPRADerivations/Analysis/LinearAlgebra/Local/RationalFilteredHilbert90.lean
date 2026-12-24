import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilterNonzero
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilterTwist
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralHilbert90

/-! # An explicit integral Hilbert 90 witness from a separating filter -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n U r A B m : PTm 1}

/-- Integral coefficients for a filter preserving the identity and
annihilating every other power in a period. -/
structure Separates (M : PRAModel) (x : M.V) (E S d n A B m : PTm 1) : Prop where
  left : integerRect A d m ∈ theory M x
  right : integerRect B d m ∈ theory M x
  unit : matEq (filtered E d A B (identityMat d) m) (identityMat d) d d ∈ theory M x
  kill : annihilates E d A B S m n ∈ theory M x

/-- A single separating filter works for every numerator and every
positive denominator satisfying the cleared norm-one condition. -/
theorem CyclicInclusion.hilbert90 (c : CyclicInclusion M x p q S P I n)
    (f : Separates M x p.enlarged.E (transportMatrix p p S) p.d n A B m)
    (iu : integerRect U p.d one ∈ theory M x) (hr : le one r ∈ theory M x)
    (hn : matEq (inst2 (cyclicReader p q (transportMatrix p p S) P n) U (var 0))
      (scaleMat (natCode (pw r n)) q.enlarged.e q.d one) q.d one ∈ theory M x) :
    let V := transportMatrix p p S
    let γ := twistedWitness p.enlarged.E V p.d U r n
    (integerRect γ p.d one ⋏ neg (vecZero γ p.d) ⋏
      matEq (algMul p.enlarged.E p.d U (matMul V γ p.d p.d one))
        (scaleMat (natCode r) γ p.d one) p.d one) ∈ theory M x := by
  refine c.solution_of_nonzero iu hn ?_
  have t := c.cyclic.descent
  ipra_derive [ord := t.source,act := t.action,hr,pos := t.positive,unit := f.unit,kill := f.kill]
  exact filtered_orbit_nonzero ord.andE₂.andE₂.andE₂.andE₂ hr pos unit
    (annihilates_twist U ord.andE₁.andE₁ act kill)

#print axioms CyclicInclusion.hilbert90

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
