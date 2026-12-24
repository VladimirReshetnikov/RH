import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCyclicKernelTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPreimageIdeal
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeContraction

/-! # Read the norm class of a prime-index kernel by contracting its lattice -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalLatticePreimage (basis preimage_mem_iff)
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matMul identityMat)
open RationalCosetCode (latticeMem)
open RationalIntegralAdjugate (weight)

variable {M : PRAModel} {x : M.V} {p q : OrderProgram} {S P I n X B k T W R m H A U L : PTm 1}

def contractedIdeal (p q : OrderProgram) (I B : PTm 1) :=
  basis B (transportMatrix q p I) p.d q.d

theorem CyclicInclusion.contracted (c : CyclicInclusion M x p q S P I n)
    (b : fullIdeal p.enlarged.E B p.d ∈ theory M x) :
    fullIdeal q.enlarged.E (contractedIdeal p q I B) q.d ∈ theory M x := by
  have h := c.cyclic.relativeNorm
  have t := c.inclusion.matrix c.law
  exact preimage_ideal (p := p.enlarged) (q := q.enlarged) h.source h.target b t.1 t.2.2.2

theorem CyclicInclusion.contract_member (c : CyclicInclusion M x p q S P I n)
    (b : fullIdeal p.enlarged.E B p.d ∈ theory M x) (ix : integerRect X q.d one ∈ theory M x)
    (mem : latticeMem B p.d (matMul (transportMatrix q p I) X p.d q.d one) ∈ theory M x) :
    latticeMem (contractedIdeal p q I B) q.d X ∈ theory M x := by
  have h := c.cyclic.relativeNorm
  ipra_derive [op := h.source,oq := h.target,iv := (c.inclusion.matrix c.law).1,b,ix,mem]
  exact (preimage_mem_iff iv b.andE₁ b.andE₂.andE₁ op.andE₂.andE₂.andE₂.andE₂
    oq.andE₂.andE₂.andE₂.andE₂ ix).iffMpr mem

theorem CyclicInclusion.contract_index (c : CyclicInclusion M x p q S P I n)
    (b : fullIdeal p.enlarged.E B p.d ∈ theory M x) (hp : prime (weight B p.d) ∈ theory M x) :
    (weight (contractedIdeal p q I B) q.d ≐ weight B p.d) ∈ theory M x := by
  have h := c.cyclic.relativeNorm
  have t := c.inclusion.matrix c.law
  ipra_derive [op := h.source,oq := h.target,iv := t.1,unit := t.2.2.1,b,hp]
  exact prime_contraction op b iv oq.andE₂.andE₂.andE₂.andE₂ oq.andE₂.andE₂.andE₁ unit hp

theorem CyclicInclusion.prime_kernel_tag (c : CyclicInclusion M x p q S P I n)
    (pres : ClassPresentations M x p.enlarged.E p.enlarged.e p.d p.enlarged.D k)
    (pair : kernelPair p.enlarged.E p.enlarged.e p.d T W R m H A U L ∈ theory M x)
    (hp : prime (kernelDegree p.enlarged.E (identityMat p.d) p.d T m) ∈ theory M x) :
    let a := classIndex p.enlarged.E p.enlarged.e p.d p.enlarged.D (identityMat p.d)
    let i := kernelAddress p.enlarged.E p.enlarged.e p.d p.enlarged.D T m a
    let ν := cyclicReader p q (transportMatrix p p S) P n
    let J := contractedIdeal p q I (idealKernel p.enlarged.E (identityMat p.d) p.d T m)
    (inst2 (normReader p.enlarged q.enlarged ν n k) i (var 0) ≐
      classIndex q.enlarged.E q.enlarged.e q.d q.enlarged.D J) ∈ theory M x := by
  have h := c.cyclic.relativeNorm
  have b := ipra_fact [ord := h.source,o := h.order.source,pair] =>
    kernel_full ord o pair.andE₁ pair.andE₂.andE₂.andE₂.andE₁
  have w := ipra_fact [ord := h.source,pair] =>
    order_kernel_weight ord pair.andE₁ pair.andE₂.andE₂.andE₂.andE₁
  refine c.kernel_tag pres pair (c.contracted b) (fun ix => c.contract_member b ix) ?_
  have pr : prime (weight (idealKernel p.enlarged.E (identityMat p.d) p.d T m) p.d) ∈ theory M x := by
    ipra_derive [w,hp]
    ipra_rw [w] using [subst_prime]
    exact hp
  exact ipra_fact [idx := c.contract_index b pr,w] => idx.eqTrans w

#print axioms CyclicInclusion.contracted
#print axioms CyclicInclusion.contract_member
#print axioms CyclicInclusion.contract_index
#print axioms CyclicInclusion.prime_kernel_tag

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
