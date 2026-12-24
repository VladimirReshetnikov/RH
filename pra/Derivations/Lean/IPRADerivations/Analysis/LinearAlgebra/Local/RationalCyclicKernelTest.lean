import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicNormContraction
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormTagsKernel

/-! # Recognize a cyclic kernel norm by contraction of the same index -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCyclicProduct
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matMul identityMat)
open RationalCosetCode (latticeMem)
open RationalIntegralAdjugate (weight)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n X J k T W R m H A U L : PTm 1}

theorem CyclicInclusion.kernel_test (c : CyclicInclusion M x p q S P I n)
    (pair : kernelPair p.enlarged.E p.enlarged.e p.d T W R m H A U L ∈ theory M x)
    (contract : ∀ {Y}, integerRect Y q.d one ∈ theory M x →
      latticeMem (idealKernel p.enlarged.E (identityMat p.d) p.d T m) p.d
        (matMul (transportMatrix q p I) Y p.d q.d one) ∈ theory M x →
      latticeMem J q.d Y ∈ theory M x)
    {V : PTm 1} (z : InIdeal M x (idealKernel p.enlarged.E (identityMat p.d) p.d T m) p.d V) :
    latticeMem J q.d (inst2 (cyclicReader p q (transportMatrix p p S) P n) V (var 0)) ∈ theory M x := by
  have h := c.cyclic.relativeNorm
  have b := ipra_fact [ord := h.source,o := h.order.source,pair] =>
    kernel_full ord o pair.andE₁ pair.andE₂.andE₂.andE₂.andE₁
  exact c.norm_contraction b contract z

theorem CyclicInclusion.kernel_tag (c : CyclicInclusion M x p q S P I n)
    (pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k)
    (pair : kernelPair p.enlarged.E p.enlarged.e p.d T W R m H A U L ∈ theory M x)
    (j : fullIdeal q.enlarged.E J q.d ∈ theory M x)
    (contract : ∀ {Y}, integerRect Y q.d one ∈ theory M x →
      latticeMem (idealKernel p.enlarged.E (identityMat p.d) p.d T m) p.d
        (matMul (transportMatrix q p I) Y p.d q.d one) ∈ theory M x →
      latticeMem J q.d Y ∈ theory M x)
    (size : (weight J q.d ≐ kernelDegree p.enlarged.E (identityMat p.d) p.d T m) ∈ theory M x) :
    let a := classIndex p.enlarged.E p.enlarged.e p.d p.enlarged.D (identityMat p.d)
    let i := kernelAddress p.enlarged.E p.enlarged.e p.d p.enlarged.D T m a
    let ν := cyclicReader p q (transportMatrix p p S) P n
    (inst2 (normReader p.enlarged q.enlarged ν n k) i (var 0) ≐
      classIndex q.enlarged.E q.enlarged.e q.d q.enlarged.D J) ∈ theory M x :=
  c.cyclic.relativeNorm.kernel_tag c.cyclic.dimension pres pair j (c.kernel_test pair contract) size

#print axioms CyclicInclusion.kernel_test
#print axioms CyclicInclusion.kernel_tag

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
