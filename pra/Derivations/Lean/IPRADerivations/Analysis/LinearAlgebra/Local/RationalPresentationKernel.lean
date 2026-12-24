import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealPresentation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelGenerators
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelGeneratorProduct
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernelQuotient

/-! # Preserving a presentation under a paired multiplication kernel -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 2250000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_and_iff)
open RationalIntegralBlocks (integerRect)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)
open RationalAlgebraQuotient (view scalar)
open RationalMatrixAlgebra (matEq matEq_trans)
open RationalMatrixValuation (nat_scale_mul)

variable {M : PRAModel} {x : M.V} {E e d D A m k X Y : PTm 1} {p T S R H I J L U V : PTm 1}

theorem compose_division {n : ℕ} {Γ : List (Fm PTm n)} {E e d D X Y p m Z U V : PTm n}
    (ord : Γ ⊢[PRAAx] orderData E e d D)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X Z) (scaleMat (natCode p) U d one) d one)
    (h : Γ ⊢[PRAAx] kernelLink E d Y m U V) (iz : Γ ⊢[PRAAx] integerRect Z d one) :
    Γ ⊢[PRAAx] kernelLink E d (algMul E d X Y) (p*m) Z V := by
  have c := ord.andE₁.andE₁
  have div := h.andE₂.andE₂
  refine .andI iz (.andI h.andE₂.andE₁ (matEq_trans ?_ (nat_scale_mul p m V d one)))
  ipra_alg_expr c with [eq,div]
  linear_combination view c Y * eq + scalar c (natCode p) * div

theorem IdealPresentation.extend (h : IdealPresentation M x E e d A m k X Y)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E A d ∈ theory M x)
    (pair : kernelPair E e d T S R p H I J L ∈ theory M x) {P Q G W : PTm 1}
    (g : kernelGenerators E e d T S p k P Q U V G W ∈ theory M x) :
    IdealPresentation M x E e d (idealKernel E A d T p) (p*m) k (algMul E d P X) (algMul E d Q Y) := by
  have hp := ipra_fact [pair] => pair.andE₂.andE₂.andE₂.andE₁
  obtain ⟨l,r⟩ := mem_and_iff.mp g
  obtain ⟨q,prod⟩ := mem_and_iff.mp r
  refine ⟨ipra_fact [hp,hm := h.positive] => Common.one_le_mul p m hp hm,?_,?_,?_⟩
  · obtain ⟨_,_,f⟩ := h.residue
    have t := ipra_fact [ord,prod,f] => product_residue_mul ord prod f
    exact ⟨_,_,t⟩
  · ipra_derive [ord,a,pair,hp,l,ix := h.integral.1,mx := h.member]
    exact kernel_multiple ord a pair.andE₁ hp l.andE₁ l.andE₂.andE₁ l.andE₂.andE₂ ix mx
  · intro Z iz mz
    have hit := ipra_fact [ord,a,pair,q,iz,mz] => paired_kernel_quotient ord a pair q iz mz
    obtain ⟨iu,r⟩ := mem_and_iff.mp hit
    obtain ⟨mu,eq⟩ := mem_and_iff.mp r
    obtain ⟨_,div⟩ := h.test iu mu
    exact ⟨_,ipra_fact [ord,eq,div,iz] => compose_division ord eq div iz⟩

theorem IdealPresentation.kernel (h : IdealPresentation M x E e d A m k X Y)
    (ord : orderData E e d D ∈ theory M x) (a : fullIdeal E A d ∈ theory M x)
    (pair : kernelPair E e d T S R p H I J L ∈ theory M x) (hk : le one k ∈ theory M x) :
    ∃ P Q, IdealPresentation M x E e d (idealKernel E A d T p) (p*m) k P Q := by
  have g := ipra_fact [ord,pair,hk] => kernel_generators ord pair hk
  exact ⟨_,_,h.extend ord a pair g⟩

#print axioms compose_division
#print axioms IdealPresentation.extend
#print axioms IdealPresentation.kernel

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
