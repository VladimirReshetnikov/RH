import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPresentationIndex
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelNormDivisor
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealRows
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormScaling

/-! # A common cofactor turns all relative sizes into element norms -/

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1550000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalIntegralAdjugate (weight)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixAlgebra (subst_identityMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A m X Y G W Z U : PTm n}

def sizeCofactor (E d m X Y : PTm n) :=
  quo (norm E d Y) (kernelDegree E (identityMat d) d X m)

ipra_subst sizeCofactor [subst_norm,subst_kernelDegree,subst_identityMat]

theorem cofactor_size (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hm : Γ ⊢[PRAAx] le one m)
    (idx : Γ ⊢[PRAAx] weight A d * kernelDegree E (identityMat d) d X m ≐ pw m d)
    (r : Γ ⊢[PRAAx] productResidue E e d m m X Y G W)
    (mz : Γ ⊢[PRAAx] latticeMem A d Z) (link : Γ ⊢[PRAAx] kernelLink E d Y m Z U) :
    Γ ⊢[PRAAx] sizeCofactor E d m X Y * relativeSize E A d Z ≐ norm E d U := by
  unfold productResidue at r
  ipra_rcases r as ⟨ix,iy,ig,_,xy,_⟩
  unfold kernelLink at link
  ipra_rcases link as ⟨iz,iu,yz⟩
  have f := factor_of_dvd (kernel_divides_norm ord (order_ideal ord) ix hm iy ig xy)
  have g := ideal_relative_exact ord a iz mz
  have b := ord.andE₂.andE₁
  have prod := (norm_product ord.andE₁.andE₁.andE₁ b iy iz).eqTrans (norm_scale b iu yz)
  apply Common.mul_cancel_eq (Common.pos_of_one_le (pw_one_le hm d))
  unfold sizeCofactor
  refine (congrMul idx.eqSymm (.eqRefl _)).eqTrans ?_
  refine Prf.eqTrans ?_ ((congrMul f.eqSymm g).eqTrans prod)
  ipra_ring

theorem cofactor_generator (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hm : Γ ⊢[PRAAx] le one m)
    (idx : Γ ⊢[PRAAx] weight A d * kernelDegree E (identityMat d) d X m ≐ pw m d)
    (r : Γ ⊢[PRAAx] productResidue E e d m m X Y G W)
    (mx : Γ ⊢[PRAAx] latticeMem A d X) :
    Γ ⊢[PRAAx] sizeCofactor E d m X Y * relativeSize E A d X ≐ norm E d G := by
  refine cofactor_size ord a hm idx r mx ?_
  have xy := r.andE₂.andE₂.andE₂.andE₂.andE₁
  exact ipra_and [r.andE₁,r.andE₂.andE₂.andE₁,
    RationalMatrixAlgebra.matEq_trans (RationalCoupled.algMul_comm ord.andE₁.andE₁ Y X) xy]

#print axioms subst_sizeCofactor

#print axioms cofactor_size
#print axioms cofactor_generator

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
