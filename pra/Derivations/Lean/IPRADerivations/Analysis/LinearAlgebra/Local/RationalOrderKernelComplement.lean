import IPRADerivations.Analysis.LinearAlgebra.Local.RationalOrderKernelTest
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPairedKernel

/-! # Products that vanish modulo the scalar

Every integral multiple of p belongs to every kernel modulo p on the
order. In particular, ZW = pF puts ZW in the kernel at T. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem latticeMem_congr)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect)
open RationalMatrixAlgebra (identityMat matEq matEq_symm)
open RationalMatrixScaling (scaleMat)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D T p X F Z W : PTm n}

theorem order_kernel_scaled (ord : Γ ⊢[PRAAx] orderData E e d D) (hp : Γ ⊢[PRAAx] le one p)
    (it : Γ ⊢[PRAAx] integerRect T d one) (ix : Γ ⊢[PRAAx] integerRect X d one)
    (iF : Γ ⊢[PRAAx] integerRect F d one)
    (eq : Γ ⊢[PRAAx] matEq X (scaleMat (natCode p) F d one) d one) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E (identityMat d) d T p) d X := by
  have a := order_ideal ord
  have k := kernel_full ord a it hp
  exact latticeMem_congr k.andE₁ k.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    (integer_scale p iF) ix (matEq_symm eq) (kernel_scaled ord a it hp iF (order_member ord iF))

theorem kernel_complement (ord : Γ ⊢[PRAAx] orderData E e d D) (hp : Γ ⊢[PRAAx] le one p)
    (it : Γ ⊢[PRAAx] integerRect T d one) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (iw : Γ ⊢[PRAAx] integerRect W d one) (iF : Γ ⊢[PRAAx] integerRect F d one)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d Z W) (scaleMat (natCode p) F d one) d one) :
    Γ ⊢[PRAAx] latticeMem (idealKernel E (identityMat d) d T p) d (algMul E d Z W) :=
  order_kernel_scaled ord hp it (integer_product ord.andE₂.andE₁ iz iw) iF eq

#print axioms order_kernel_scaled
#print axioms kernel_complement

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
