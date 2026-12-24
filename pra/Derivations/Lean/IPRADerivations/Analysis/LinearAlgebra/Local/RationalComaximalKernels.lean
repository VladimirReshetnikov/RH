import IPRADerivations.Analysis.LinearAlgebra.Local.RationalComaximalSplit
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealKernelIntersection

/-! # Comaximal multiplication kernels

A decomposition U + V = e with TU divisible by m and SV divisible
by n suffices to intersect the two kernels by applying them in
succession. This works even for equal moduli. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalBlockTriangular (matAdd subst_matAdd)
open RationalCosetCode (latticeMem latticeMem_congr)
open RationalIntegralBlocks (integerRect subst_integerRect integer_add)
open RationalMatrixAlgebra (matEq subst_matEq)
open RationalMatrixScaling (scaleMat subst_scaleMat)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (algMul subst_algMul)

variable {k : ℕ} {Γ : List (Fm PTm k)} {E e d D A T m S n U V R W X : PTm k}

def separates (E e d T m S n U V R W : PTm k) :=
  integerRect U d one ⋏ integerRect V d one ⋏ integerRect R d one ⋏ integerRect W d one ⋏
  matEq (matAdd U V d one) e d one ⋏
  matEq (algMul E d T U) (scaleMat (natCode m) R d one) d one ⋏
  matEq (algMul E d S V) (scaleMat (natCode n) W d one) d one

ipra_subst separates {l} [subst_integerRect,subst_matEq,subst_matAdd,subst_algMul,subst_scaleMat,subst_natCode]

theorem kernel_both (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (is' : Γ ⊢[PRAAx] integerRect S d one) (hn : Γ ⊢[PRAAx] le one n)
    (sep : Γ ⊢[PRAAx] separates E e d T m S n U V R W)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (ht : Γ ⊢[PRAAx] latticeMem (idealKernel E A d T m) d X)
    (hs : Γ ⊢[PRAAx] latticeMem (idealKernel E A d S n) d X) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E (idealKernel E A d T m) d S n) d X := by
  unfold separates at sep
  ipra_rcases sep as ⟨iu,iv,ir,iw,split,tu,sv⟩
  have p := kernel_full ord a it hm
  have q := kernel_full ord p is' hn
  ipra_rcases kernel_image ord a is' hn ix hs as ⟨ma,iy,my,eq⟩
  have base := ord.andE₂.andE₁
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have iux := integer_product base iu ix
  have ivx := integer_product base iv ix
  have left := kernel_member ord p is' hn iux (kernel_multiple ord a it hm iu ir tu ix ma)
    (integer_product base iu iy) (kernel_multiple ord a it hm iu ir tu iy my)
    (scale_product U ord.andE₁.andE₁ eq)
  have right := kernel_multiple ord p is' hn iv iw sv ix ht
  have sum := ideal_add q.andE₁ q.andE₂.andE₁ hd iux left ivx right
  exact latticeMem_congr q.andE₁ q.andE₂.andE₁ hd (integer_add iux ivx) ix
    (split_product X ord.andE₁.andE₁.andE₁ split) sum

theorem kernel_restrict_iff (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (is' : Γ ⊢[PRAAx] integerRect S d one) (hn : Γ ⊢[PRAAx] le one n)
    (sep : Γ ⊢[PRAAx] separates E e d T m S n U V R W)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (ht : Γ ⊢[PRAAx] latticeMem (idealKernel E A d T m) d X) :
    Γ ⊢[PRAAx] Fm.iff (latticeMem (idealKernel E (idealKernel E A d T m) d S n) d X)
      (latticeMem (idealKernel E A d S n) d X) := by
  have p := kernel_full ord a it hm
  have inc := (kernel_data ord a it hm).andE₂.andE₂
  exact .iffI (.impI (kernel_mono ord.wk a.wk p.wk inc.wk is'.wk hn.wk ix.wk Prf.hyp0))
    (.impI (kernel_both ord.wk a.wk it.wk hm.wk is'.wk hn.wk sep.wk ix.wk ht.wk Prf.hyp0))

#print axioms subst_separates
#print axioms kernel_both
#print axioms kernel_restrict_iff

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
