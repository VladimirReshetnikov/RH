import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionNorm
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilteredHilbert90

/-! # A twisted equation from a cleared orbit product

A separating filter detects a nonzero orbit sum for every numerator.
When the orbit product equals r^n times the unit, a column of that sum
gives a nonzero integral solution of U · Sγ = rγ. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1650000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalBlockTriangular (zeroMat)
open RationalCyclicProduct (scaledOrbit twistedMatrix twistedWitness orbitProduct
  annihilates_twist filtered_orbit_nonzero twisted_solution)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matMul)
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n A B m U r : PTm 1}

theorem PeriodicAction.nonzero_orbit (t : PeriodicAction M x p S n)
    (f : Separates M x p.E S p.d n A B m) (U : PTm 1) (hr : le one r ∈ theory M x) :
    neg (matEq (scaledOrbit (twistedMatrix p.E S p.d U) p.d r n)
      (zeroMat p.d p.d) p.d p.d) ∈ theory M x := by
  ipra_derive [ord := t.source,act := t.action,hr,pos := t.positive,unit := f.unit,kill := f.kill]
  exact filtered_orbit_nonzero ord.andE₂.andE₂.andE₂.andE₂ hr pos unit
    (annihilates_twist U ord.andE₁.andE₁ act kill)

theorem PeriodicAction.orbit_solution (t : PeriodicAction M x p S n)
    (f : Separates M x p.E S p.d n A B m)
    (iu : integerRect U p.d one ∈ theory M x) (hr : le one r ∈ theory M x)
    (eq : matEq (orbitProduct p.E p.e S p.d U n)
      (scaleMat (natCode (pw r n)) p.e p.d one) p.d one ∈ theory M x) :
    let γ := twistedWitness p.E S p.d U r n
    (integerRect γ p.d one ⋏ neg (vecZero γ p.d) ⋏
      matEq (algMul p.E p.d U (matMul S γ p.d p.d one))
        (scaleMat (natCode r) γ p.d one) p.d one) ∈ theory M x := by
  ipra_derive [ord := t.source,act := t.action,is' := t.integral,iu,per := t.period,
    eq,nz := t.nonzero_orbit f U hr]
  exact twisted_solution ord.andE₁.andE₁ ord.andE₂.andE₁ act is' iu per eq nz

#print axioms PeriodicAction.nonzero_orbit
#print axioms PeriodicAction.orbit_solution

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
