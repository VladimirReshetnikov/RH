import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelImageColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelPreimageColumns

/-! # A homothety restricts to the two multiplication kernels

Use the same multiplier and denominator. The two column tests
supply integral changes of generators for the restricted lattices. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (sameLattice factorMatrix factor_of_columns chain_full)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect integer_regular)
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (vecZero)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B T m U r V W : PTm n}

theorem kernel_homothety (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (iu : Γ ⊢[PRAAx] integerRect U d one)
    (lu : Γ ⊢[PRAAx] neg (vecZero U d)) (hr : Γ ⊢[PRAAx] le one r)
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d U) (scaleMat (natCode r) A d d) d V W) :
    let M := multiplied E (idealKernel E B d T m) d U
    let S := scaleMat (natCode r) (idealKernel E A d T m) d d
    Γ ⊢[PRAAx] sameLattice M S d (factorMatrix M S d d) (factorMatrix S M d d) := by
  have ka := kernel_full ord a it hm
  have kb := kernel_full ord b it hm
  have f := chain_full (integer_regular ord.andE₂.andE₁ iu) (norm_nonzero ord.andE₁ lu)
    kb.andE₁ kb.andE₂.andE₁
  have s := integer_scale r ka.andE₁
  have g := factor_of_columns f.andE₁ f.andE₂ s
    (kernel_preimage_columns ord a b it hm iu lu hr span)
  have h := factor_of_columns s (scale_positive ka.andE₁ ka.andE₂.andE₁ hr) f.andE₁
    (kernel_columns ord a b it hm iu lu hr span)
  exact ipra_and [g.andE₁,h.andE₁,g.andE₂,h.andE₂]

theorem kernel_equivalent (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (hit : Γ ⊢[PRAAx] homothetyBit E e d D A B ≐ one) :
    Γ ⊢[PRAAx] homothetyBit E e d D (idealKernel E A d T m) (idealKernel E B d T m) ≐ one := by
  ipra_rcases homothetyBit_spec ord.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂
    a.andE₁ a.andE₂.andE₁ b.andE₁ b.andE₂.andE₁ hit as ⟨iu,lu,_,span⟩
  exact equivalent_of_span ord (kernel_full ord a it hm) (kernel_full ord b it hm) b.andE₂.andE₁ lu
    (kernel_homothety ord a b it hm iu lu b.andE₂.andE₁ span)

#print axioms kernel_homothety
#print axioms kernel_equivalent

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
