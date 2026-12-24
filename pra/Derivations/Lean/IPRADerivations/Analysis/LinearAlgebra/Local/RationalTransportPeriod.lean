import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTransportPower
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates

/-! # Periods and fixed columns under a change of basis -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 930000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicAction (power_intertwine)
open RationalIntegralAdjugate (weight)
open RationalKernelProduct (cancel_left)
open RationalMatrixAlgebra

section
variable {n : ℕ} {Γ : List (Fm PTm n)} {G V S d N X : PTm n}

theorem period_of_intertwining (pg : Γ ⊢[PRAAx] le one (weight G d))
    (h : Γ ⊢[PRAAx] matEq (matMul G V d d d) (matMul S G d d d) d d)
    (per : Γ ⊢[PRAAx] matEq (RationalCyclicAction.power S d N) (identityMat d) d d) :
    Γ ⊢[PRAAx] matEq (RationalCyclicAction.power V d N) (identityMat d) d d := by
  apply cancel_left pg
  exact ipra_chain matEq_trans [matEq_symm (power_intertwine N (matEq_symm h)),
    matMul_congr_left G d d d per,matMul_id_left G d d,matEq_symm (matMul_id_right G d d)]

theorem fixed_of_intertwining {r : PTm n}
    (h : Γ ⊢[PRAAx] matEq (matMul G V d r r) (matMul S G d d r) d r)
    (fix : Γ ⊢[PRAAx] matEq (matMul V X r r one) X r one) :
    Γ ⊢[PRAAx] matEq (matMul S (matMul G X d r one) d d one) (matMul G X d r one) d one :=
  matEq_trans (matMul_replace_left X one (matEq_symm h)) (matMul_replace_right G d fix)

end

variable {M : PRAModel} {x : M.V} {p : OrderProgram} {S N X : PTm 1}

theorem UnitalTransport.period (t : UnitalTransport M x p p S)
    (law : ∀ U, preservesAction p p S U ∈ theory M x)
    (per : matEq (RationalCyclicAction.power S p.d N) (identityMat p.d) p.d p.d ∈ theory M x) :
    matEq (RationalCyclicAction.power (transportMatrix p p S) p.d N) (identityMat p.d) p.d p.d ∈ theory M x :=
  ipra_fact [op := t.source,h := t.commute law,per] =>
    period_of_intertwining (OrderProgram.basis_data (p := p) op).andE₂.andE₁ h per

theorem UnitalTransport.fixed (t : UnitalTransport M x p p S)
    (law : ∀ U, preservesAction p p S U ∈ theory M x)
    (fix : matEq (matMul (transportMatrix p p S) X p.d p.d one) X p.d one ∈ theory M x) :
    matEq (matMul S (matMul p.basis X p.d p.d one) p.d p.d one)
      (matMul p.basis X p.d p.d one) p.d one ∈ theory M x :=
  ipra_fact [h := t.commute law,fix] => fixed_of_intertwining h fix

#print axioms period_of_intertwining
#print axioms fixed_of_intertwining
#print axioms UnitalTransport.period
#print axioms UnitalTransport.fixed

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
