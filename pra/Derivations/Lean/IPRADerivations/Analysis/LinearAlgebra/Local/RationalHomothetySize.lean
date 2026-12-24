import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalNormScaling
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIdealRows

/-! # Relative size is invariant under a lattice homothety

The multiplier and the scalar change the indices of the ambient
lattice and of the principal sublattice by the same ratio. Cancel
the positive index of the scaled target to compare the two sizes. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation

open_ipra
open RationalCosetCode (latticeMem sameLattice sameLattice_weight)
open RationalDeterminantTransfer (absolute_weight scaled_weight)
open RationalDivision (rationalEq_symm rationalEq_trans)
open RationalImageTransport (integer_scale)
open RationalIntegralAdjugate (weight)
open RationalIntegralBlocks (integerBasis integerRect integer_regular integer_mul)
open RationalMatrixAlgebra (matEq)
open RationalMatrixScaling (scaleMat)
open RationalOrthogonalBasis (natCode_inj)
open RationalSignedInteger (natCode)
open RationalStarAlgebraTraceForm (algMul)

variable {n : ℕ} {Γ : List (Fm PTm n)} {E e d D A B X Y Z b U V : PTm n}

theorem homothety_weight (base : Γ ⊢[PRAAx] integerBasis E d)
    (ia : Γ ⊢[PRAAx] integerRect A d d) (ib : Γ ⊢[PRAAx] integerRect B d d)
    (ix : Γ ⊢[PRAAx] integerRect X d one)
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d X) (scaleMat (natCode b) A d d) d U V) :
    Γ ⊢[PRAAx] norm E d X * weight B d ≐ pw b d * weight A d := by
  have vol := sameLattice_weight (integer_mul (integer_regular base ix) ib) (integer_scale b ia) span
  have scale := natCode_inj (rationalEq_trans (rationalEq_symm (absolute_weight (integer_scale b ia)))
    (scaled_weight b ia))
  exact ipra_chain [mul_comm _ _, ← multiplied_weight base ib ix, vol, scale]

theorem homothety_size_at (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (z : Γ ⊢[PRAAx] fullIdeal E B d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (memY : Γ ⊢[PRAAx] latticeMem B d Y)
    (memZ : Γ ⊢[PRAAx] latticeMem A d Z) (hb : Γ ⊢[PRAAx] le one b)
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d X) (scaleMat (natCode b) A d d) d U V)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X Y) (scaleMat (natCode b) Z d one) d one) :
    Γ ⊢[PRAAx] relativeSize E B d Y ≐ relativeSize E A d Z := by
  have base := ord.andE₂.andE₁
  have vol := homothety_weight base a.andE₁ z.andE₁ ix span
  have pos := Common.one_le_mul _ _ (pw_one_le hb d) a.andE₂.andE₁
  apply Common.mul_cancel_eq (Common.pos_of_one_le pos)
  exact ipra_chain [← congrMul vol (.eqRefl (relativeSize E B d Y)), mul_assoc _ _ _,
    congrMul (.eqRefl _) (ideal_relative_exact ord z iy memY),
    norm_product ord.andE₁.andE₁.andE₁ base ix iy, norm_scale base iz eq,
    ← congrMul (.eqRefl _) (ideal_relative_exact ord a iz memZ), ← mul_assoc _ _ _]

theorem homothety_size (ord : Γ ⊢[PRAAx] orderData E e d D)
    (a : Γ ⊢[PRAAx] fullIdeal E A d) (z : Γ ⊢[PRAAx] fullIdeal E B d)
    (ix : Γ ⊢[PRAAx] integerRect X d one) (iy : Γ ⊢[PRAAx] integerRect Y d one)
    (iz : Γ ⊢[PRAAx] integerRect Z d one) (memY : Γ ⊢[PRAAx] latticeMem B d Y)
    (memZ : Γ ⊢[PRAAx] latticeMem A d Z)
    (span : Γ ⊢[PRAAx] sameLattice (multiplied E B d X) (scaledTarget A B d) d U V)
    (eq : Γ ⊢[PRAAx] matEq (algMul E d X Y) (scaleMat (natCode (weight B d)) Z d one) d one) :
    Γ ⊢[PRAAx] relativeSize E B d Y ≐ relativeSize E A d Z :=
  homothety_size_at ord a z ix iy iz memY memZ z.andE₂.andE₁ span eq

#print axioms homothety_weight
#print axioms homothety_size_at
#print axioms homothety_size

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation
