import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelMemberTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalActionMemberMaps
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalTwistedKernelProduct

/-! # Transporting all membership tests for the cyclic image of a kernel element -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1300000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalMatrixAlgebra
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {M : PRAModel} {x : M.V} {p : OrderProgram}
variable {A B U V b c S n k X Y Z : PTm 1}

theorem PeriodicAction.kernel_test {J : PTm 1} (t : PeriodicAction M x p S n)
    (a : fullIdeal p.E A p.d ∈ theory M x) (r : fullIdeal p.E B p.d ∈ theory M x)
    (u : MemberHomothety M x p.E p.d A (actionIdeal p S n A) U b)
    (v : MemberHomothety M x p.E p.d B (actionIdeal p S n B) V c)
    (h : IdealPresentation M x p.E p.e p.d B k k X Y)
    (z : InIdeal M x (idealKernel p.E A p.d X k) p.d Z) (y : InIdeal M x B p.d J) :
    let C := scaleMat (natCode b) V p.d one
    let D := scaleMat (natCode c) U p.d one
    ∃ W, InIdeal M x A p.d W ∧
      matEq (algMul p.E p.d J (algMul p.E p.d D (matMul S Z p.d p.d one)))
        (scaleMat (natCode k) (algMul p.E p.d C W) p.d one) p.d one ∈ theory M x := by
  obtain ⟨_,y',back⟩ := v.action_back t r y
  obtain ⟨_,w,eq⟩ := h.kernel_quotient t.source a z y'
  obtain ⟨W,g,forward⟩ := u.action_forward t a w
  refine ⟨W,g,?_⟩
  ipra_derive [ord := t.source,act := t.action,eq,forward,back]
  exact twisted_kernel_product ord.andE₁.andE₁ act eq forward back

#print axioms PeriodicAction.kernel_test

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
