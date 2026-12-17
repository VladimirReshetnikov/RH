import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalConjugation

/-! # Gaussian rationals fixed by conjugation

The conjugate has the same denominator as the original value in its
raw representation. Uniqueness of the numerator forces its imaginary
component to vanish. Fixed points are already canonical, so projecting
to the real part and embedding back recovers the exact code. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerDecayRealSamples

open_ipra
open GaussianRationalConjugation (point point_represents)
open GaussianRationalHorner (represents_congr canonical_unique canonical_congr)
open GaussianRationalL1 (rawGaussian rawDen raw_represents raw_den_positive)
open GaussianRationalReciprocal (conjugate)
open ComplexLogarithmRemainder (re im)
open RationalGaussianEmbedding (embed native)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem fixed_raw_imaginary_zero (q : PTm n) (h : Γ ⊢[PRAAx] point q ≐ q) : Γ ⊢[PRAAx]
    ZT.eq (im (rawGaussian q)) (ZT.ofNat zero) := by
  have other := represents_congr h (GaussianRootAlgebra.equal_refl _) (.eqRefl _)
    (point_represents q (rawGaussian q) (rawDen q) (raw_den_positive q) (raw_represents q))
  have same := GaussianReciprocalHorner.numerator_unique q (rawGaussian q) (conjugate (rawGaussian q)) (rawDen q)
    (raw_represents q) other
  have eq := GaussianRootAlgebra.equal_im same
  simp only [GaussianRationalReciprocal.im_conjugate] at eq
  apply RationalNormalForm.positive_integer_cancel two _ _ (le_succ_self one)
  ipra_lc eq

theorem fixed_axis_embedding (q : PTm n) (h : Γ ⊢[PRAAx] point q ≐ q) : Γ ⊢[PRAAx]
    embed (fstT q) ≐ q := by
  have imZero := fixed_raw_imaginary_zero q h
  have realValue : Γ ⊢[PRAAx] GaussianRootAlgebra.equal (rawGaussian q) (native (re (rawGaussian q))) := by
    apply GaussianRootAlgebra.equal_of_values
    · simp only [native,ComplexLogarithmRemainder.eval_re_code]
    · simpa only [native,ComplexLogarithmRemainder.eval_im_code] using ZT.toZ_eq imZero
  exact canonical_unique _ _ _ (rawDen q) (RationalGaussianEmbedding.embed_canonical _)
    (canonical_congr h.eqSymm (GaussianRationalConjugation.point_canonical q)) (raw_den_positive q)
    (RationalGaussianEmbedding.embed_from_representation _ _ _ (raw_represents q).andE₁)
    (represents_congr (.eqRefl _) realValue (.eqRefl _) (raw_represents q))

#print axioms fixed_raw_imaginary_zero
#print axioms fixed_axis_embedding

end LeanProofs.IPRA.Analysis.GaussianEulerDecayRealSamples
