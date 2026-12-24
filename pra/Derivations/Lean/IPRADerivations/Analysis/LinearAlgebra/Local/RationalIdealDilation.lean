import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelImageColumns
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealClassIndex

/-! # Rescaling does not change the class of an ideal

The identity multiplier compares a full ideal with its dilation,
and also identifies any two choices of integral generators for
the same lattice. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (sameLattice columnsIn factorMatrix factor_of_columns
  sameLattice_right)
open RationalImageTransport (integer_scale)
open RationalMatrixAlgebra (identityMat)
open RationalMatrixScaling (scaleMat scaleMat_one)
open RationalSignedInteger (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B m : PTm n}

theorem unit_image (A : PTm n) (ord : Γ ⊢[PRAAx] orderData E e d D) :
    Γ ⊢[PRAAx] sameLattice (multiplied E A d e) A d (identityMat d) (identityMat d) :=
  sameLattice_right (homothety_refl A ord.andE₁.andE₁.andE₁) (scaleMat_one A d d)

theorem dilation_full (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] fullIdeal E (scaleMat (natCode m) A d d) d := by
  have i := integer_scale m a.andE₁
  have p := scale_positive a.andE₁ a.andE₂.andE₁ hm
  have hd := ord.andE₂.andE₂.andE₂.andE₂
  have pe := norm_nonzero ord.andE₁ (unit_live ord.andE₁.andE₁.andE₁ hd)
  exact .andI i (.andI p (transfer_stable ord.andE₁.andE₁ ord.andE₂.andE₁ a.andE₁ a.andE₂.andE₁ hd
    a.andE₂.andE₂ i p pe (unit_image _ ord)))

theorem dilation_class (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] classIndex E e d D (scaleMat (natCode m) A d d) ≐ classIndex E e d D A := by
  have b := dilation_full ord a hm
  have live := unit_live ord.andE₁.andE₁.andE₁ ord.andE₂.andE₂.andE₂.andE₂
  exact (classIndex_eq ord a b (equivalent_of_span ord a b hm live (unit_image _ ord))).eqSymm

theorem class_of_columns (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (b : Γ ⊢[PRAAx] fullIdeal E B d)
    (ab : Γ ⊢[PRAAx] columnsIn A B d d) (ba : Γ ⊢[PRAAx] columnsIn B A d d) :
    Γ ⊢[PRAAx] classIndex E e d D A ≐ classIndex E e d D B := by
  have f := factor_of_columns a.andE₁ a.andE₂.andE₁ b.andE₁ ab
  have g := factor_of_columns b.andE₁ b.andE₂.andE₁ a.andE₁ ba
  have s : Γ ⊢[PRAAx] sameLattice A B d (factorMatrix A B d d) (factorMatrix B A d d) :=
    ipra_and [f.andE₁,g.andE₁,f.andE₂,g.andE₂]
  have h := RationalCosetCode.sameLattice_trans (unit_image A ord) s
  have live := unit_live ord.andE₁.andE₁.andE₁ ord.andE₂.andE₂.andE₂.andE₂
  exact (classIndex_eq ord b a (equivalent_of_span ord b a (le_refl one) live
    (sameLattice_right h (RationalMatrixAlgebra.matEq_symm (scaleMat_one B d d))))).eqSymm

#print axioms unit_image
#print axioms dilation_full
#print axioms dilation_class
#print axioms class_of_columns

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
