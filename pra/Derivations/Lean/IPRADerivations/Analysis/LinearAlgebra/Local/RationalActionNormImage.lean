import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionMembers
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormTestCongruence
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicNormInvariant

/-! # Read images of ideals under periodic actions with the norm machinery -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq matMul)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {ν : PTm 2}
variable {n S P X Y A J : PTm 1}

theorem PeriodicAction.norm_image (t : PeriodicAction M x p S n) (a : fullIdeal p.E A p.d ∈ theory M x) :
    NormImage M x p p (actionReader S p.d) A (actionIdeal p S n A) := by
  refine ⟨a,t.ideal a,?_,?_⟩
  · intro X u
    rw [actionReader_at]
    exact t.push a u
  · intro L b s _ _ _ test Y y
    obtain ⟨X,u,eq⟩ := t.onto a y
    have z := test u
    rw [actionReader_at] at z
    exact z.congr eq

def ActionInvariant (M : PRAModel) (x : M.V) (p q : OrderProgram) (S : PTm 1) (ν : PTm 2) : Prop :=
  ∀ {X}, integerRect X p.d one ∈ theory M x →
    matEq (inst2 ν (matMul S X p.d p.d one) (var 0)) (inst2 ν X (var 0)) q.d one ∈ theory M x

theorem CyclicDescent.action_invariant (h : CyclicDescent M x p q S P n) :
    ActionInvariant M x p.enlarged q.enlarged S (cyclicReader p q S P n) := by
  intro X ix
  rw [cyclicReader_at,cyclicReader_at]
  exact h.invariant ix

#print axioms PeriodicAction.norm_image
#print axioms CyclicDescent.action_invariant

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
