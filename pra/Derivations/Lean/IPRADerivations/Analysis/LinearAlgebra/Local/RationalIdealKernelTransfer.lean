import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealCriterion
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMultiplierExchange
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalHomothetyPreimage

/-! # A multiplication congruence follows a change of ideal representative

The auxiliary column solving TX = mZ may vanish. Use the two
integral coordinate maps on all members, including zero, to move
this witness between the two ideals. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)
open RationalCosetCode (sameLattice)
open RationalOrthogonalBasis (vecZero)
open RationalIntegralAdjugate (weight)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B T m X Y U V W r : PTm n}

theorem kernel_transfer (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (lu : Γ ⊢[PRAAx] neg (vecZero U d)) (hb : Γ ⊢[PRAAx] le one r)
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d U)
      (scaleMat (natCode r) A d d) d V W)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mx : Γ ⊢[PRAAx] latticeMem B d X)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (my : Γ ⊢[PRAAx] latticeMem A d Y)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d U X) (scaleMat (natCode r) Y d one) d one) :
    Γ ⊢[PRAAx] Fm.iff (latticeMem (idealKernel E B d T m) d X)
      (latticeMem (idealKernel E A d T m) d Y) := by
  have comm := ord.andE₁.andE₁
  refine .iffI (.impI ?_) (.impI ?_)
  · ipra_rcases kernel_image ord.wk b.wk it.wk hm.wk ix.wk Prf.hyp0 as ⟨_,iz,mz,h⟩
    ipra_rcases move_member ord.wk a.wk b.wk iz mz span.wk as ⟨iw,mw,k⟩
    exact kernel_member ord.wk a.wk it.wk hm.wk iy.wk my.wk iw mw (exchange comm.wk hb.wk eq.wk k h)
  · ipra_rcases kernel_image ord.wk a.wk it.wk hm.wk iy.wk Prf.hyp0 as ⟨_,iw,mw,h⟩
    ipra_rcases preimage_member ord.wk a.wk b.wk iw mw span.wk as ⟨iz,mz,k⟩
    exact kernel_member ord.wk b.wk it.wk hm.wk ix.wk mx.wk iz mz
      (exchange_reflect comm.wk (norm_nonzero ord.andE₁ lu).wk eq.wk k h)

theorem send_kernel (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (mx : Γ ⊢[PRAAx] latticeMem B d X) :
    Γ ⊢[PRAAx] Fm.iff (latticeMem (idealKernel E B d T m) d X)
      (latticeMem (idealKernel E A d T m) d (sendMember E e d D A B X)) := by
  ipra_rcases homothetyBit_spec ord.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    a.andE₁ a.andE₂.andE₁ b.andE₁ b.andE₂.andE₁ hit as ⟨_,lu,_,span⟩
  ipra_rcases move_member (b := weight B d) ord a b ix mx span as ⟨iy,my,eq⟩
  exact kernel_transfer ord a b it hm lu b.andE₂.andE₁ span ix mx iy my eq

#print axioms kernel_transfer
#print axioms send_kernel

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
