import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealKernelTransfer

/-! # Lifting generators through a homothety of congruence kernels

Each generator of the target kernel is a member of the target ideal.
Lift it through the homothety and use reflection of the kernel test.
The lifted column then gives integral coordinates for the scaled
generator in the image of the source kernel. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn sameLattice subst_sameLattice latticeMem subst_latticeMem
  code_zero_of_product member_of_chain)
open RationalImageTransport (integer_scale)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_regular)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (matEq_refl matEq_symm matEq_trans)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_mul_right)
open RationalNegacyclic (integer_standard)
open RationalOrthogonalBasis (vecZero subst_vecZero)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (stdCol matMul_stdCol colOfMat subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B T m U r V W j : PTm n}

private theorem kernel_preimage_column (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (iu : Γ ⊢[PRAAx] integerRect U d one)
    (lu : Γ ⊢[PRAAx] neg (vecZero U d)) (hb : Γ ⊢[PRAAx] le one r)
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d U) (scaleMat (natCode r) A d d) d V W)
    (hj : Γ ⊢[PRAAx] lt j d) :
    Γ ⊢[PRAAx] latticeMem (multiplied E (idealKernel E B d T m) d U) d
      (colOfMat (scaleMat (natCode r) (idealKernel E A d T m) d d) j d) := by
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have ka := kernel_data ord a it hm
  have kb := kernel_data ord b it hm
  have istd := integer_standard hj
  have iy := integer_mul ka.andE₁ istd
  have ky := code_zero_of_product ka.andE₁ ka.andE₂.andE₁ hd iy istd (matEq_refl _ _ _)
  have my := (kernel_image ord a it hm iy ky).andE₁
  ipra_rcases preimage_member ord a b iy my span as ⟨ix,mx,eq⟩
  have kx := (kernel_transfer ord a b it hm lu hb span ix mx iy my eq).iffMpr ky
  refine member_of_chain (integer_regular ord.andE₂.andE₁ iu) (norm_nonzero ord.andE₁ lu)
    kb.andE₁ kb.andE₂.andE₁ hd (integer_column (integer_scale r ka.andE₁) hj) ix kx ?_
  exact ipra_chain matEq_trans [matEq_symm (matMul_stdCol _ _ _ _ hj),
    scaleMat_mul_right (natCode r) (idealKernel E A d T m) (stdCol d j) d d one, matEq_symm eq]

theorem kernel_preimage_columns (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (iu : Γ ⊢[PRAAx] integerRect U d one)
    (lu : Γ ⊢[PRAAx] neg (vecZero U d)) (hb : Γ ⊢[PRAAx] le one r)
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d U) (scaleMat (natCode r) A d d) d V W) :
    Γ ⊢[PRAAx] columnsIn (multiplied E (idealKernel E B d T m) d U)
      (scaleMat (natCode r) (idealKernel E A d T m) d d) d d := by
  unfold columnsIn
  ipra_enter [hj] with [ord,a,b,it,hm,iu,lu,hb,span] using [subst_orderData,subst_fullIdeal,
    subst_integerRect,neg,subst_vecZero,subst_sameLattice,subst_multiplied,subst_idealKernel,
    subst_scaleMat,subst_natCode,subst_latticeMem,subst_colOfMat]
  exact kernel_preimage_column ord a b it hm iu lu hb span hj

#print axioms kernel_preimage_columns

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
