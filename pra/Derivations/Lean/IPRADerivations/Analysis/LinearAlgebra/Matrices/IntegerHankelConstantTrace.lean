import IPRADerivations.Analysis.LinearAlgebra.Matrices.IntegerHankelConstantMoments
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.RationalEmbeddedRadius

/-! # Rounding sampled moments with an integral constant weight

A pure sample close to an integer within 1/E gives a sample with
constant weight a close to a times that integer within 1/D, provided
|a| D ≤ E. If D > 2, rounding must recover that product. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.Analysis.IntegerHankelGenerator

open_ipra
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalMetric (distanceBounded)
open GaussianRationalMomentSamples (total at_sample)
open GaussianRationalNearestInteger (nearest_of_lt_half)
open GaussianRationalRoundedPower (distance_mul_left_one)
open GaussianRationalSyntheticDivision (qmul_congr)
open IntegerHankel (signed trace)
open IntegerHankelSampling (observed)
open RationalGaussianEmbedding (embed embed_congr embed_multiply exact_bound)
open RationalIntegerNormalization (normalize normalize_preserves_value)
open RationalSignedInteger (normalize_one normalize_one_mul normalize_one_congr)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A U m i D E : PTm n} {a : ZT n}

theorem integer_moment (h : Γ ⊢[PRAAx] constantWeights U m (embed (normalize a one)))
    (he : Γ ⊢[PRAAx] le one E)
    (pureClose : Γ ⊢[PRAAx] distanceBounded (total (pure A m) m i)
      (embed (trace (powers A m) i)) one E) :
    Γ ⊢[PRAAx] distanceBounded (total (labels A U m) m i)
      (embed (normalize (a*signed (powers A m) i) one)) (zabs a) E := by
  let b := signed (powers A m) i
  have bound := exact_bound (Γ := Γ) (le_refl one) (normalize_preserves_value a one (le_refl one))
  have eq := (qmul_congr (Γ := Γ) (.eqRefl (embed (normalize a one)))
    (embed_congr (normalize_one b).eqSymm)).eqTrans
      ((embed_multiply _ _).eqSymm.eqTrans (embed_congr (normalize_one_mul a b)))
  exact distance_congr (constant_moment A i h).eqSymm eq (Common.mul_one_right _) (.eqRefl E)
    (distance_mul_left_one he bound pureClose)

theorem constant_trace (h : Γ ⊢[PRAAx] constantWeights U m (embed (normalize a one)))
    (hi : Γ ⊢[PRAAx] lt i m) (he : Γ ⊢[PRAAx] le one E) (hd : Γ ⊢[PRAAx] lt two D)
    (cost : Γ ⊢[PRAAx] le (zabs a*D) E)
    (pureClose : Γ ⊢[PRAAx] distanceBounded (total (pure A m) m i)
      (embed (trace (powers A m) i)) one E) :
    Γ ⊢[PRAAx] ZT.eq (signed (traces A U m) i) (a*signed (powers A m) i) ⋏
      distanceBounded (total (labels A U m) m i) (observed (traces A U m) i) one D := by
  have hd' := le_trans Common.one_le_two (le_of_lt hd)
  have e := distance_radius_mono _ _ _ E one D he hd'
    (le_congr (.eqRefl _) (one_mul E).eqSymm cost) (integer_moment h he pureClose)
  have near := nearest_of_lt_half _ one D _
    (lt_congr (Common.mul_one_right two).eqSymm (.eqRefl _) hd) e
  have read := ZT.eq_trans (at_sample (labels A U m) m m i hi) near
  exact .andI read (distance_congr (.eqRefl _) (embed_congr (normalize_one_congr read).eqSymm)
    (.eqRefl _) (.eqRefl _) e)

#print axioms integer_moment
#print axioms constant_trace

end LeanProofs.IPRA.Analysis.IntegerHankelGenerator
