import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealKernelTransfer

/-! # Images of multiplication kernels under a homothety

For a column X of the source kernel, write UX = rY using the
homothety. Transfer puts Y in the target kernel. The coordinates
of Y there also express UX in the scaled target kernel. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (columnsIn sameLattice subst_sameLattice latticeMem subst_latticeMem
  code_zero_of_product product_of_code_zero)
open RationalDeterminantTransfer (absolute_weight scaled_weight)
open RationalDivision (rationalEq_refl rationalEq_symm rationalEq_trans)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerRect subst_integerRect integer_mul integer_regular)
open RationalLatticeBox (integer_column)
open RationalMatrixAlgebra (matEq matEq_refl matEq_symm matEq_trans matMul_assoc)
open RationalMatrixScaling (scaleMat subst_scaleMat scaleMat_congr_matEq scaleMat_mul_right)
open RationalNegacyclic (integer_standard)
open RationalOrthogonalBasis (vecZero subst_vecZero natCode_inj)
open RationalSignedInteger (natCode subst_natCode)
open RationalStarAlgebraTraceForm (algMul matMul_stdCol subst_colOfMat)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B T m U r V W X Y Z : PTm n}

theorem scale_positive (ia : Γ ⊢[PRAAx] integerRect A d d)
    (pa : Γ ⊢[PRAAx] le one (weight A d)) (hr : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] le one (weight (scaleMat (natCode r) A d d) d) := by
  have w := natCode_inj (rationalEq_trans (rationalEq_symm (absolute_weight (integer_scale r ia)))
    (scaled_weight r ia))
  exact le_congr (.eqRefl _) w.eqSymm (Common.one_le_mul _ _ (pw_one_le hr d) pa)

theorem member_of_scale (ia : Γ ⊢[PRAAx] integerRect A d d)
    (pa : Γ ⊢[PRAAx] le one (weight A d)) (hr : Γ ⊢[PRAAx] le one r)
    (hd : Γ ⊢[PRAAx] le one d) (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (iy : Γ ⊢[PRAAx] integerRect Y d one) (my : Γ ⊢[PRAAx] latticeMem A d Y)
    (eq : Γ ⊢[PRAAx] matEq Z (scaleMat (natCode r) Y d one) d one) :
    Γ ⊢[PRAAx] latticeMem (scaleMat (natCode r) A d d) d Z := by
  have pos := scale_positive ia pa hr
  have p := product_of_code_zero ia pa iy my
  refine code_zero_of_product (integer_scale r ia) pos hd iz p.andE₁ ?_
  exact ipra_chain matEq_trans [eq, scaleMat_congr_matEq (rationalEq_refl _) p.andE₂,
    matEq_symm (scaleMat_mul_right (natCode r) A _ d d one)]

theorem kernel_image_member (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (lu : Γ ⊢[PRAAx] neg (vecZero U d)) (hb : Γ ⊢[PRAAx] le one r)
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d U) (scaleMat (natCode r) A d d) d V W)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (kx : Γ ⊢[PRAAx] latticeMem (idealKernel E B d T m) d X)
    (iz : Γ ⊢[PRAAx] integerRect Z d one)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d U X) Z d one) :
    Γ ⊢[PRAAx] latticeMem (scaleMat (natCode r) (idealKernel E A d T m) d d) d Z := by
  have mx := (kernel_image ord b it hm ix kx).andE₁
  ipra_rcases move_member ord a b ix mx span as ⟨iy,my,h⟩
  have ky := (kernel_transfer ord a b it hm lu hb span ix mx iy my h).iffMp kx
  have ka := kernel_data ord a it hm
  exact member_of_scale ka.andE₁ ka.andE₂.andE₁ hb ord.andE₂.andE₂.andE₂.andE₂ iz iy ky
    (matEq_trans (matEq_symm eq) h)

theorem kernel_columns (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (it : Γ ⊢[PRAAx] integerRect T d one) (hm : Γ ⊢[PRAAx] le one m)
    (iu : Γ ⊢[PRAAx] integerRect U d one)
    (lu : Γ ⊢[PRAAx] neg (vecZero U d)) (hb : Γ ⊢[PRAAx] le one r)
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d U) (scaleMat (natCode r) A d d) d V W) :
    Γ ⊢[PRAAx] columnsIn (scaleMat (natCode r) (idealKernel E A d T m) d d)
      (multiplied E (idealKernel E B d T m) d U) d d := by
  unfold columnsIn
  ipra_enter [hj] with [ord,a,b,it,hm,iu,lu,hb,span] using [subst_orderData,subst_fullIdeal,
    subst_integerRect,neg,subst_vecZero,subst_sameLattice,subst_multiplied,subst_idealKernel,
    subst_scaleMat,subst_natCode,subst_latticeMem,subst_colOfMat]
  have kb := kernel_data ord b it hm
  have ij := integer_standard hj
  have ix := integer_mul kb.andE₁ ij
  have kx := code_zero_of_product kb.andE₁ kb.andE₂.andE₁ ord.andE₂.andE₂.andE₂.andE₂ ix ij
    (matEq_refl _ _ _)
  have iz := integer_column (integer_mul (integer_regular ord.andE₂.andE₁ iu) kb.andE₁) hj
  refine kernel_image_member ord a b it hm lu hb span ix kx iz ?_
  exact matEq_trans (matEq_symm (matMul_assoc _ _ _ _ _ _ _)) (matMul_stdCol _ _ _ _ hj)

#print axioms scale_positive
#print axioms member_of_scale
#print axioms kernel_image_member
#print axioms kernel_columns

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
