import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelTransition
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalAdjustedWitness
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelCoordinates
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDualClearing

/-! # Two tests suffice for cyclic transport of the kernel -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1850000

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
open RationalAlgebraQuotient (view)
open RationalKernelProduct (cancel_left)
open RationalLevelBasis (cancel_scale)

/-- Evaluate the transported test at k times the unit, then at the
presentation generator X. Only the second cancellation needs a field. -/
theorem PeriodicAction.kernel_step (t : PeriodicAction M x p S n)
    (a : fullIdeal p.E A p.d ∈ theory M x) (r : fullIdeal p.E B p.d ∈ theory M x)
    (u : MemberHomothety M x p.E p.d A (actionIdeal p S n A) U b)
    (v : MemberHomothety M x p.E p.d B (actionIdeal p S n B) V c)
    (h : IdealPresentation M x p.E p.e p.d B k k X Y)
    (ke : InIdeal M x B p.d (scaleMat (natCode k) p.e p.d one))
    (z : InIdeal M x (idealKernel p.E A p.d X k) p.d Z) :
    let C := scaleMat (natCode b) V p.d one
    let D := scaleMat (natCode c) U p.d one
    ∃ W, InIdeal M x (idealKernel p.E A p.d X k) p.d W ∧
      matEq (algMul p.E p.d D (matMul S Z p.d p.d one)) (algMul p.E p.d C W) p.d one
        ∈ theory M x := by
  intro C D
  obtain ⟨W,w,test⟩ := t.kernel_test a r u v h z ke
  have eq : matEq (algMul p.E p.d D (matMul S Z p.d p.d one)) (algMul p.E p.d C W) p.d one
      ∈ theory M x := by
    ipra_derive [ord := t.source,hk := h.positive,test]
    have comm := ord.andE₁.andE₁
    apply cancel_scale hk
    dsimp only [C,D]
    ipra_alg_expr comm with [test]
    linear_combination test
  obtain ⟨W',w',atX⟩ := t.kernel_test a r u v h z (J := X) ⟨h.integral.1,h.member⟩
  refine ⟨W,h.kernel_of_product t.source a w w' ?_,eq⟩
  ipra_derive [ord := t.source,hb := u.positive,lv := v.live,eq,atX]
  have comm := ord.andE₁.andE₁
  apply cancel_left (norm_nonzero ord.andE₁ (scaled_live comm hb lv))
  change _ ⊢[PRAAx] matEq (algMul p.E p.d C (algMul p.E p.d X W))
    (algMul p.E p.d C (scaleMat (natCode k) W' p.d one)) p.d one
  dsimp only [C,D] at eq ⊢
  ipra_alg_expr comm with [eq,atX]
  linear_combination atX - view comm X * eq

#print axioms PeriodicAction.kernel_step

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
