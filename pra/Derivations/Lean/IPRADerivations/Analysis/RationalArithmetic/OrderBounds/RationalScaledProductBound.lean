import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalNormalizedProduct
import IPRADerivations.Analysis.RationalArithmetic.PrimeDivisibility.RationalTwistExpansion

/-! # Splitting a product with an integer divisor

If the first factor has a known integer bound and is divided by T,
the second can spend a factor T in its own bound. This permits
different choices of local denominators at a fixed global scale. -/

set_option autoImplicit false
set_option maxHeartbeats 985000
set_option maxRecDepth 21500

namespace LeanProofs.IPRA.Analysis.RationalGaussianEmbedding

open_ipra

open LeanProofs.IPRA.IntOrder (zabs zabs_ofNat)
open GaussianRationalHorner (qmul)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_product_one_left)
open GaussianRationalSyntheticBounds (natCode)
open RationalArithmetic (multiply)
open RationalDivision (divide divide_multiply_right reciprocal)
open RationalIntegerNormalization (normalize_preserves_value)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalTwistFactor (reciprocal_natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g y Z X A B T K : PTm n}

theorem divide_nat_bound (ht : Γ ⊢[PRAAx] le one T)
    (hg : Γ ⊢[PRAAx] bounded (embed g) X one) :
    Γ ⊢[PRAAx] bounded (embed (divide g (natCode T))) X T := by
  have inv : Γ ⊢[PRAAx] bounded (embed (reciprocal (natCode T))) one T := by
    refine bound_congr (embed_congr (reciprocal_natCode ht)).eqSymm (.eqRefl _) (.eqRefl _) ?_
    apply (bounded_fraction_iff one ht ht (normalize_preserves_value (ZT.ofNat one) _ ht)).iffMpr
    exact le_congr (congrMul (zabs_ofNat one).eqSymm (.eqRefl T)) (.eqRefl _) (le_refl _)
  exact bound_congr (embed_multiply g (reciprocal (natCode T))).eqSymm (Common.mul_one_right X)
    (.eqRefl _) (bounded_product_one_left ht hg inv)

theorem scaled_product_bound (ht : Γ ⊢[PRAAx] le one T) (hb : Γ ⊢[PRAAx] le one B)
    (hg : Γ ⊢[PRAAx] bounded (embed g) X one)
    (hy : Γ ⊢[PRAAx] bounded (embed (divide y Z)) (T*K) B) (cap : Γ ⊢[PRAAx] le (X*K) A) :
    let t := divide (multiply (divide g (natCode T)) y) Z
    Γ ⊢[PRAAx] le (zabs (numeratorOf t)*B) (denominatorOf t*A) := by
  intro t
  let h := divide g (natCode T)
  have eq : Γ ⊢[PRAAx] embed t ≐ qmul (embed h) (embed (divide y Z)) :=
    (embed_congr (divide_multiply_right h y Z)).eqTrans (embed_multiply _ _)
  have b := bound_congr eq.eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product _ _ _ _ _ _ ht hb (divide_nat_bound ht hg) hy)
  have h₁ := (bounded_embed_iff t _ (Common.one_le_mul _ _ ht hb)).iffMp b
  apply Common.mul_cancel_le ht
  ipra_le sl h₁ + 𝔞 (T*denominatorOf t)*sl cap

#print axioms divide_nat_bound
#print axioms scaled_product_bound

end LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
