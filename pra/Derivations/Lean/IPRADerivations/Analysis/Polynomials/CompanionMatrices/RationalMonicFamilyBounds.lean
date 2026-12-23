import IPRADerivations.Analysis.Polynomials.Coefficients.NamedCoefficients.GaussianCoefficientNameBounds
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicFamilyProduct
import IPRADerivations.Analysis.RationalArithmetic.FiniteProducts.Estimates.RationalProductBounds

/-! # Norm bounds for a product in a rational monic algebra

Each factor may have its own rational upper bound A/B on the geometric
mean of its conjugate magnitudes. Scaling by a rational of magnitude at
most B/A puts its norm in the closed unit ball. The bounds are preserved
by multiplication and reduction modulo the monic polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 720000

namespace LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct

open_ipra
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianPolynomialMonicCompanion (rowShape)
open GaussianRationalMetric (bounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_power bounded_product)
open RationalGaussianEmbedding (embed embed_equal embed_multiply subst_embed)
open RationalMonicConstant (constant)
open RationalMonicConvolutionNorm (norm_multiply_remainder)
open RationalMonicScalarNorm (norm)
open RationalMonicSplitProduct (productRemainder)
open RationalScalarPowerGaussianEmbedding (power_embedding)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G m A B c N x : PTm n} {f : PTm 2}

theorem norm_constant_bound (F m c A B : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded (embed c) A B) :
    Γ ⊢[PRAAx] bounded (embed (norm F (constant c m) m)) (pw A m) (pw B m) := by
  have e := (embed_equal _ _ (RationalMonicConstant.scalar F m c hm hf)).eqTrans
    (power_embedding c m)
  exact bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) (bounded_power _ _ _ _ hb h)

theorem scaled_norm_one (hm : Γ ⊢[PRAAx] le one m) (len : Γ ⊢[PRAAx] length F ≐ m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (ha : Γ ⊢[PRAAx] le one A) (hb : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] bounded (embed (norm F G m)) (pw A m) (pw B m))
    (hc : Γ ⊢[PRAAx] bounded (embed c) B A) :
    Γ ⊢[PRAAx] bounded (embed (norm F (productRemainder F G (constant c m) m) m)) one one := by
  have e := (embed_equal _ _ (norm_multiply_remainder _ _ _ _ hm len hf hg
    (RationalMonicConstant.shape c m))).eqTrans (embed_multiply _ _)
  have cap := bounded_product _ _ _ _ _ _ (pw_one_le hb m) (pw_one_le ha m) h
    (norm_constant_bound F m c B A hm hf ha hc)
  refine bound_congr e.eqSymm (.eqRefl _) (.eqRefl _) ?_
  exact bounded_radius_mono _ _ _ _ _ (Common.one_le_mul _ _ (pw_one_le hb m) (pw_one_le ha m))
    (le_refl one) (le_congr (by ipra_ring) (by ipra_ring) (le_refl (pw A m * pw B m))) cap

theorem norm_fold_bound (J : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (len : Γ ⊢[PRAAx] length F ≐ m) (hf : Γ ⊢[PRAAx] rowShape F m zero)
    (rows : Γ ⊢[PRAAx] shapes f m N x)
    (each : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      bounded (embed (norm (Syn.shift F) (inst2 f (var 0) (Syn.shift x)) (Syn.shift m)))
        (Syn.shift J) one)) :
    Γ ⊢[PRAAx] bounded (embed (norm F (fold f F m N x) m)) (pw J N) one := by
  refine bound_congr (embed_equal _ _ (norm_fold hm len hf rows)).eqSymm (.eqRefl _) (.eqRefl _)
    (RationalProductBounds.product_bound _ _ _ _ ?_)
  ipra_enter [hi] using [subst_arg]
  ipra_rw [norms_at] using [subst_bounded,subst_embed]
  exact each.allOpen.wk.impE hi

#print axioms norm_constant_bound
#print axioms scaled_norm_one
#print axioms norm_fold_bound

end LeanProofs.IPRA.Analysis.RationalMonicFamilyProduct
