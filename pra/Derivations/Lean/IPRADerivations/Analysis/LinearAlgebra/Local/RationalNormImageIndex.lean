import IPRADerivations.Analysis.LinearAlgebra.Local.RationalCoprimeKernelDegree
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalNormPresentation
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationPair

/-! # Preservation of the ideal index by a relative norm

Both kernel weights are gcds of an absolute element norm with a
modulus power. The relative degree accounts for the dimension change. -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1350000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open RationalCosetCode (weight_id)
open RationalCoupled (algMul_comm)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (identityMat matEq_trans)

variable {k : ℕ} {Γ : List (Fm PTm k)} {E e d D B m X Y G W : PTm k}

theorem presentation_degree (ord : Γ ⊢[PRAAx] orderData E e d D)
    (b : Γ ⊢[PRAAx] fullIdeal E B d) (hm : Γ ⊢[PRAAx] le one m)
    (r : Γ ⊢[PRAAx] productResidue E e d m m X Y G W) :
    Γ ⊢[PRAAx] kernelDegree E B d Y m ≐ gcd (pw m d) (norm E d X) := by
  have pair := presentation_pair ord hm r
  unfold productResidue at r
  ipra_rcases r as ⟨ix,iy,ig,iw,xy,err⟩
  have yx := matEq_trans (algMul_comm ord.andE₁.andE₁ Y X) xy
  refine kernel_degree_gcd (X := X) (Y := Y) (U := G) (V := G) (G := G) (W := W) ord b pair ?_
  unfold kernelNormPair
  exact ipra_and [ix,iy,ig,ig,ig,iw,yx,xy,xy,err]

theorem order_kernel_weight (ord : Γ ⊢[PRAAx] orderData E e d D)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] weight (idealKernel E (identityMat d) d Y m) d ≐
      kernelDegree E (identityMat d) d Y m :=
  ipra_chain [← kernel_volume ord (order_ideal ord) iy hm,
    congrMul (weight_id d) (.eqRefl _),one_mul _]

theorem RelativeNorm.image_index {M : PRAModel} {x : M.V} {p q : OrderProgram}
    {ν : PTm 2} {n A X Y m : PTm 1} (h : RelativeNorm M x p q ν n)
    (dim : (p.d ≐ n * q.d) ∈ theory M x) (a : IdealPresentation M x p.E p.e p.d A m m X Y) :
    (weight (idealKernel q.E (identityMat q.d) q.d (inst2 ν Y (var 0)) (pw m n)) q.d ≐
      weight (idealKernel p.E (identityMat p.d) p.d Y m) p.d) ∈ theory M x := by
  obtain ⟨_,_,r⟩ := a.residue
  obtain ⟨_,_,_,ip,iq,ig,cop,xy,split⟩ := h.split a
  obtain ⟨ix,iy⟩ := a.integral
  ipra_derive [src := h.source,tgt := h.target,dim,hm := a.positive,r,iy,
    iα := h.integral ix,iβ := h.integral iy,abs := h.absolute ix,ip,iq,ig,cop,xy,split]
  have pos := pw_one_le hm n
  have sizes := (pw_pow m n q.d).eqTrans (congrAp2 powF dim.eqSymm (.eqRefl m))
  exact ipra_chain [order_kernel_weight tgt iβ pos,
    coprime_kernel_degree tgt (order_ideal tgt) pos iα iβ ig xy cop ip iq split,
    Gcd.congrGcd sizes abs, ← presentation_degree src (order_ideal src) hm r,
    ← order_kernel_weight src iy hm]

#print axioms presentation_degree
#print axioms order_kernel_weight
#print axioms RelativeNorm.image_index

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
