import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianCoordinateBounds

/-! # Bounding a complex value by its two rational coordinates

The two coordinates may use different radii. Adding those radii
suffices for the complex norm and preserves the common scale. -/

set_option autoImplicit false
set_option maxHeartbeats 1140000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.RationalGaussianEmbedding

open_ipra

open GaussianCoordinateRadius (native_squared)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded bounded_iff)

variable {n : ℕ} {Γ : List (Fm PTm n)} {z x y A C T : PTm n}

theorem bounded_of_coordinates (ht : Γ ⊢[PRAAx] le one T)
    (real : Γ ⊢[PRAAx] bounded (embed (fstT z)) A T)
    (imag : Γ ⊢[PRAAx] bounded (embed (sndT z)) C T) :
    Γ ⊢[PRAAx] bounded z (A+C) T := by
  have den := raw_den_positive (Γ := Γ) z
  have rep := raw_represents (Γ := Γ) z
  have r := (bounded_fraction_iff A den ht rep.andE₁).iffMp real
  have s := (bounded_fraction_iff C den ht rep.andE₂).iffMp imag
  apply (bounded_iff z _ _ _ _ den ht rep).iffMpr
  have sq := Common.add_le_add (Common.mul_le_mul r r) (Common.mul_le_mul s s)
  refine le_trans (le_congr ?_ (.eqRefl _) sq) ?_
  · refine Prf.eqTrans ?_ (congrMul (.eqRefl _) (native_squared (rawGaussian z)).eqSymm)
    ipra_ring
  · exact le_of_eq_add (d := two*A*C*rawDen z*rawDen z) (by ipra_ring)

theorem bounded_pair (ht : Γ ⊢[PRAAx] le one T)
    (real : Γ ⊢[PRAAx] bounded (embed x) A T) (imag : Γ ⊢[PRAAx] bounded (embed y) C T) :
    Γ ⊢[PRAAx] bounded (pairT x y) (A+C) T :=
  bounded_of_coordinates ht
    (GaussianRationalReciprocal.bound_congr (embed_congr (fst_pair _ _).eqSymm) (.eqRefl _) (.eqRefl _) real)
    (GaussianRationalReciprocal.bound_congr (embed_congr (snd_pair _ _).eqSymm) (.eqRefl _) (.eqRefl _) imag)

#print axioms bounded_of_coordinates
#print axioms bounded_pair

end LeanProofs.IPRA.Analysis.RationalGaussianEmbedding
