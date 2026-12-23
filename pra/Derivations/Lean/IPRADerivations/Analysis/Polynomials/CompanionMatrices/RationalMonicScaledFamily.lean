import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFamilyBounds
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFlatNorm
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.FactorOperations.RationalProductCorrection

/-! # Rescaling a family in one monic algebra

Divide each factor by a rational scalar before multiplication.
The result is a single list of coefficients. Restoring the product of
the scalars to the power of the degree recovers the original norm.
The scalars may be chosen separately for every factor. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalArithmetic (multiply subst_multiply)
open RationalDivision (reciprocal subst_reciprocal rationalEq_multiply_congr
  rationalEq_refl rationalEq_trans rationalEq_symm)
open RationalGaussianEmbedding (embed subst_embed)
open RationalMonicAction (flat)
open RationalMonicConstant (constant subst_constant)
open RationalMonicConvolutionNorm (norm_multiply_remainder)
open RationalMonicRepresentation (flat_norm flat_norm_code)
open RationalMonicScalarNorm (norm subst_norm)
open RationalMonicSplitProduct (productRemainder product_remainder_shape subst_productRemainder)
open RationalPrimeValuation (nonzero)
open RationalProductCorrection (product_correction reciprocal_correction)
open RationalScalarDeterminantGaussianEmbedding (product)
open RationalScalarPowerGaussianEmbedding (power)
open RationalScalarRows (rows)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F m N x : PTm n} {f c : PTm 2}

def scaled (f c : PTm 2) : PTm 2 :=
  let m := fstT (sndT (var 1))
  let x := sndT (sndT (var 1))
  productRemainder (fstT (var 1)) (inst2 f (var 0) x)
    (constant (reciprocal (inst2 c (var 0) x)) m) m

theorem scaled_at (f c : PTm 2) (i F m x : PTm n) :
    Γ ⊢[PRAAx] inst2 (scaled f c) i (arg F m x) ≐
      productRemainder F (inst2 f i x) (constant (reciprocal (inst2 c i x)) m) m := by
  have pair := snd_pair (Γ := Γ) F (pairT m x)
  have param := (congrSnd pair).eqTrans (snd_pair m x)
  have degree := (congrFst pair).eqTrans (fst_pair m x)
  change Γ ⊢[PRAAx] Syn.subst ![i,arg F m x] (scaled f c) ≐ _
  ipra_congr (productRemainder (var 0) (inst2 f (var 1) (var 2))
    (constant (reciprocal (inst2 c (var 1) (var 2))) (var 3)) (var 3) : PTm 4)
    with [fst_pair F (pairT m x),.eqRefl i,param,degree]
    using [subst_productRemainder,subst_constant,subst_reciprocal,subst_inst2,scaled,arg]

theorem scaled_shapes (f c : PTm 2) (F m N x : PTm n) :
    Γ ⊢[PRAAx] shapes (scaled f c) m N (arg F m x) := by
  unfold shapes
  ipra_enter [_hi] using [subst_arg]
  ipra_rw [scaled_at] using [subst_rowShape]
  exact product_remainder_shape _ _ _ _

def packed (f c : PTm 2) (F m N x : PTm n) :=
  flat (fold (scaled f c) F m N (arg F m x)) m

theorem packed_bound (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (caps : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      bounded (embed (norm (Syn.shift F)
        (productRemainder (Syn.shift F) (inst2 f (var 0) (Syn.shift x))
          (constant (reciprocal (inst2 c (var 0) (Syn.shift x))) (Syn.shift m)) (Syn.shift m))
        (Syn.shift m))) one one)) :
    Γ ⊢[PRAAx] bounded (embed (norm F (rows (packed f c F m N x) m) m)) one one := by
  refine bound_congr (flat_norm F _ m hm hf (shape (scaled f c) F m N (arg F m x))).eqSymm
    (pw_base_one N) (.eqRefl _) (norm_fold_bound one hm len hf (scaled_shapes _ _ _ _ _ _) ?_)
  ipra_enter [hi] using [subst_arg]
  ipra_rw [scaled_at] using [subst_bounded,subst_embed,subst_norm]
  exact caps.allOpen.wk.impE hi

private theorem cancel_one {X C : PTm n} (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (hx : Γ ⊢[PRAAx] rowShape X m zero) (hc : Γ ⊢[PRAAx] nonzero C) :
    Γ ⊢[PRAAx] rationalEq (multiply
      (norm F (productRemainder F X (constant (reciprocal C) m) m) m) (power C m)) (norm F X m) := by
  have prod := norm_multiply_remainder F X _ m hm len hf hx (RationalMonicConstant.shape (reciprocal C) m)
  have con := RationalMonicConstant.scalar F m (reciprocal C) hm hf
  have first := rationalEq_trans prod (rationalEq_multiply_congr (rationalEq_refl _) con)
  exact rationalEq_trans (rationalEq_multiply_congr first (rationalEq_refl _))
    (reciprocal_correction _ m hc)

theorem packed_cancel (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hs : Γ ⊢[PRAAx] shapes f m N x)
    (live : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶ nonzero (inst2 c (var 0) (Syn.shift x)))) :
    Γ ⊢[PRAAx] rationalEq (multiply (norm F (rows (packed f c F m N x) m) m) (power (product c N x) m))
      (norm F (fold f F m N x) m) := by
  unfold packed
  ipra_rw [flat_norm_code F _ m hm hf (shape _ _ _ _ _)] using [subst_rationalEq,subst_multiply]
  have left := norm_fold hm len hf (scaled_shapes f c F m N x)
  refine rationalEq_trans (rationalEq_multiply_congr left (rationalEq_refl _))
    (rationalEq_trans ?_ (rationalEq_symm (norm_fold hm len hf hs)))
  refine product_correction _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hm,len,hf] using [subst_length,subst_rowShape,subst_arg]
  ipra_rw [norms_at,norms_at,scaled_at] using [subst_rationalEq,subst_multiply,subst_norm]
  exact cancel_one hm len hf (hs.allOpen.wk.impE hi) (live.allOpen.wk.impE hi)

#print axioms scaled_at
#print axioms scaled_shapes
#print axioms packed_bound
#print axioms packed_cancel

end LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct
