import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrbitRatio
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalFilteredOrbitSolution

/-! # Integral Hilbert 90 for two columns with equal orbit products -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1700000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra
open RationalCoupled (algMul_comm)
open RationalOrthogonalBasis (vecZero)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S n A B m C D : PTm 1}

def orbitWitness {k : ℕ} (E e S d C D n : PTm k) :=
  twistedWitness E S d (ratioNumerator E e d C D) (norm E d D) n

ipra_subst orbitWitness [subst_twistedWitness,subst_ratioNumerator,subst_norm]

theorem PeriodicAction.equal_orbits (t : PeriodicAction M x p S n)
    (f : Separates M x p.E S p.d n A B m)
    (ic : integerRect C p.d one ∈ theory M x) (id : integerRect D p.d one ∈ theory M x)
    (ld : neg (vecZero D p.d) ∈ theory M x)
    (eq : matEq (orbitProduct p.E p.e S p.d C n) (orbitProduct p.E p.e S p.d D n) p.d one
      ∈ theory M x) :
    let γ := orbitWitness p.E p.e S p.d C D n
    (integerRect γ p.d one ⋏ neg (vecZero γ p.d) ⋏
      matEq (algMul p.E p.d C (matMul S γ p.d p.d one)) (algMul p.E p.d D γ) p.d one)
        ∈ theory M x := by
  have ord := t.source
  have pos := ipra_fact [ord,ld] => norm_nonzero ord.andE₁ ld
  have clear := ipra_fact [ord,ic,id,pos] => ratio_clear ord ic id pos
  have h := ipra_fact [ord,act := t.action,u := t.unit,id,pos,eq] => orbit_ratio ord act u id pos eq
  have sol := t.orbit_solution f (ipra_fact [clear] => clear.andE₁) pos h
  ipra_derive [ord,pos,clear,sol]
  have comm := ord.andE₁.andE₁
  exact .andI sol.andE₁ (.andI sol.andE₂.andE₁ (quotient_interchange comm pos clear.andE₂
    (matEq_trans (algMul_comm comm _ _) sol.andE₂.andE₂)))

#print axioms subst_orbitWitness

#print axioms PeriodicAction.equal_orbits

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
