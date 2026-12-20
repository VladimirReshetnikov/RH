import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRadiusBounds
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianPositiveRealArithmetic
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianNaturalFraction

/-! Cancel a nonzero nonnegative factor by multiplying by its reciprocal radius. -/

set_option autoImplicit false
set_option maxHeartbeats 200000

namespace LeanProofs.IPRA.Analysis.GaussianPositiveCancellation

open_ipra
open GaussianRadiusBounds (zero_of_numerator)
open GaussianDominantPairAlgebra (radiusPoint radius_represents)
open GaussianNaturalFraction (natural_radius radius_reciprocal)
open GaussianPositiveRealArithmetic
  (positive positive_congr positive_as_radius positive_from_representation positive_multiply numerator)
open GaussianRationalConjugation (point point_congr point_embed)
open GaussianRationalHorner (canonical qmul qzero ofGaussian_canonical)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalSyntheticDivision (qmul_congr qone)
open GaussianReciprocalHorner (qmul_associative qmul_one_right)
open RationalGaussianEmbedding (canonical_axis_roundtrip)
open RationalSupMetric (denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem point_eq_of_positive {q : PTm n}
    (hq : Γ ⊢[PRAAx] canonical q)
    (hp : Γ ⊢[PRAAx] positive q) :
    Γ ⊢[PRAAx] point q ≐ q := by
  have hax := canonical_axis_roundtrip q hq hp.andE₁
  exact (point_congr hax.eqSymm).eqTrans ((point_embed (fstT q)).eqTrans hax)

theorem positive_cancel_radius {a b y : PTm n} (ha : Γ ⊢[PRAAx] le one a)
    (hb : Γ ⊢[PRAAx] le one b) (hy : Γ ⊢[PRAAx] canonical y)
    (h : Γ ⊢[PRAAx] positive (qmul (radiusPoint a b) y)) :
    Γ ⊢[PRAAx] positive y := by
  have hp := positive_from_representation (radiusPoint b a) b a
    (ofGaussian_canonical _ _ ha) ha (radius_represents b a ha)
  have e := (qmul_associative (Γ := Γ) (radiusPoint b a) (radiusPoint a b) y).eqSymm.eqTrans
    ((qmul_congr (radius_reciprocal a b ha hb) (.eqRefl y)).eqTrans
      ((qmul_commutative qone y).eqTrans (qmul_one_right y hy)))
  exact positive_congr e (positive_multiply _ _ hp h)

theorem positive_cancel_natural {d q : PTm n}
    (hd : Γ ⊢[PRAAx] le one d)
    (hq : Γ ⊢[PRAAx] canonical q)
    (h : Γ ⊢[PRAAx] positive (qmul (naturalPoint d) q)) :
    Γ ⊢[PRAAx] positive q :=
  positive_cancel_radius hd (le_refl one) hq
    (positive_congr (qmul_congr (natural_radius d) (.eqRefl q)) h)

theorem positive_cancel_left {x y : PTm n}
    (hx : Γ ⊢[PRAAx] canonical x)
    (hy : Γ ⊢[PRAAx] canonical y)
    (hpx : Γ ⊢[PRAAx] positive x)
    (hne : Γ ⊢[PRAAx] neg (x ≐ qzero))
    (hxy : Γ ⊢[PRAAx] positive (qmul x y)) :
    Γ ⊢[PRAAx] positive y := by
  let N := numerator (fstT x)
  let D := denominatorOf (fstT x)
  have hD := RationalArgmin.denominator_positive (Γ := Γ) (fstT x)
  have hX := positive_as_radius x hx hpx
  have hN : Γ ⊢[PRAAx] le one N := by
    refine .orE (zero_or_succ N) ?_ (Order.zero_lt_of_eq_succ Prf.hyp0)
    ipra_branch hz with [hD, hX, hne]
    exact .botE _ (hne.impE (hX.eqTrans (zero_of_numerator hz hD)))
  exact positive_cancel_radius hN hD hy (positive_congr (qmul_congr hX (.eqRefl y)) hxy)

#print axioms point_eq_of_positive
#print axioms positive_cancel_radius
#print axioms positive_cancel_natural
#print axioms positive_cancel_left

end LeanProofs.IPRA.Analysis.GaussianPositiveCancellation
