import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedDistance
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedScaling

/-! # Adding and scaling absolute errors of embedded rational codes -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGaussianEmbedding

open_ipra
open GaussianRationalDistanceOrder (distance_triangle_same)
open GaussianRationalMetric (bounded)
open GaussianRationalReciprocal (bound_congr bounded_product_one)
open RationalArithmetic (multiply)
open RationalDivision (subtract)
open RationalSignedInteger (natCode natCode_represents)

variable {n : ℕ} {Γ : List (Fm PTm n)} {x y z A B : PTm n}

theorem embed_triangle
    (a : Γ ⊢[PRAAx] bounded (embed (subtract x y)) A one)
    (b : Γ ⊢[PRAAx] bounded (embed (subtract y z)) B one) :
    Γ ⊢[PRAAx] bounded (embed (subtract x z)) (A+B) one :=
  bound_congr (embed_subtract x z).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_triangle_same _ (embed y) _ _ _ _ (le_refl one)
      (bound_congr (embed_subtract x y) (.eqRefl _) (.eqRefl _) a)
      (bound_congr (embed_subtract y z) (.eqRefl _) (.eqRefl _) b))

theorem scale_bound (d : PTm n) (h : Γ ⊢[PRAAx] bounded (embed x) A one) :
    Γ ⊢[PRAAx] bounded (embed (multiply (natCode d) x)) (d*A) one := by
  have nat : Γ ⊢[PRAAx] bounded (embed (natCode d)) d one :=
    bound_congr (.eqRefl _) (LeanProofs.IPRA.IntOrder.zabs_ofNat d) (.eqRefl _)
      (exact_bound (le_refl one) (natCode_represents d))
  exact bound_congr (embed_multiply _ _).eqSymm (.eqRefl _) (.eqRefl _) (bounded_product_one nat h)

#print axioms embed_triangle
#print axioms scale_bound

end LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
