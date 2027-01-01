import IPRADerivations.Core.Chain
import IPRADerivations.Core.InductTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalCartesian
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianRationalSquareCancellation
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalDirectionNormalizer
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianCoordinateBounds
import IPRADerivations.Analysis.RationalArithmetic.Powers.GaussianPowers.GaussianRationalRoundedPower
import IPRADerivations.Foundations.IntervalBranch

/-! # Selecting an imaginary square root from a Gaussian rational sample

Read the sign of the sample's imaginary numerator. The distance to the
opposite root is at least one, so cancellation of the difference of
squares preserves the input error bound. -/

set_option autoImplicit false
set_option maxHeartbeats 700000

namespace LeanProofs.IPRA.Analysis.GaussianImaginaryBranch

open_ipra
open LeanProofs.IPRA.Foundations.IntervalBranch (below of_le of_lt)
open LeanProofs.IPRA.IntOrder (zabs zabs_sq)
open ComplexLogarithmRemainder (add im scale normSq)
open GaussianArctangentCayleyValues (imaginaryPoint imaginaryCode)
open GaussianIntegerCircleProjection (plane sign im_plane sign_square)
open GaussianRationalCircleParametrization (bit)
open GaussianRationalDirectionNormalizer (negativeBit negative_bit_boolean negative_bit_sign)
open GaussianRationalHorner (qmul qadd ofGaussian ofGaussian_represents represents_rescale
  represents_congr qadd_represents)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (distanceBounded qnegative bounded qsub)
open GaussianRationalConjugation (point)
open GaussianRationalLowerBounds (lower lower_from_representation)
open GaussianRationalDistanceOrder (distance_congr)
open GaussianRationalReciprocal (qone bound_congr)
open GaussianRootAlgebra (im_add im_scale equal_refl)

variable {n : ℕ} {Γ : List (Fm PTm n)} {J A B ε : PTm n}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

/-- Zero chooses the positive imaginary axis, including a real input. -/
def flag (J : PTm n) := negativeBit (im (rawGaussian J))

/-- The two embeddings of a Gaussian rational, indexed by the flag. -/
def choice (ε z : PTm n) := below ε one z (point z)

private def root (ε : PTm n) := ofGaussian (plane zero one ε) one

ipra_subst flag [↓GaussianRationalDirectionNormalizer.subst_negativeBit,
  ComplexLogarithmRemainder.subst_im,GaussianRationalL1.subst_rawGaussian]
ipra_subst choice [Foundations.IntervalBranch.subst_below,GaussianRationalConjugation.subst_point]
ipra_subst root [GaussianRationalHorner.subst_ofGaussian,GaussianIntegerCircleProjection.subst_plane]

theorem flag_bit (J : PTm n) : Γ ⊢[PRAAx] bit (flag J) := negative_bit_boolean _

theorem choice_zero (z : PTm n) : Γ ⊢[PRAAx] choice zero z ≐ z :=
  of_lt _ _ (le_refl one)

theorem choice_one (z : PTm n) : Γ ⊢[PRAAx] choice one z ≐ point z :=
  of_le _ _ (le_refl one)

private theorem root_eq (h : Γ ⊢[PRAAx] bit ε) :
    Γ ⊢[PRAAx] root ε ≐ choice ε imaginaryPoint := by
  ipra_cases h as [p,m]
  · ipra_rw [p,choice_zero] using [subst_root,subst_choice]
    ipra_gauss_eq using [root,plane,sign,imaginaryPoint,imaginaryCode]
  · ipra_rw [m,choice_one,GaussianRationalCartesian.conjugate] using [subst_root,subst_choice]
    ipra_gauss_eq using [root,plane,sign,imaginaryPoint,imaginaryCode]

private theorem root_square (h : Γ ⊢[PRAAx] bit ε) :
    Γ ⊢[PRAAx] qmul (root ε) (root ε) ≐ qnegative qone := by
  ipra_cases h as [p,m]
  · ipra_rw [p] using [GaussianRationalHorner.subst_qmul,subst_root]
    ipra_gauss_eq using [root,plane,sign]
  · ipra_rw [m] using [GaussianRationalHorner.subst_qmul,subst_root]
    ipra_gauss_eq using [root,plane,sign]

private theorem opposite_lower (J : PTm n) :
    Γ ⊢[PRAAx] lower (qadd J (root (flag J))) one one := by
  let E := rawDen J
  let a := rawGaussian J
  let b := plane zero one (flag J)
  let s := add a (scale E b)
  let v := im a
  have he := raw_den_positive (Γ := Γ) J
  have sum := qadd_represents J (root (flag J)) a (scale E b) E he (raw_represents J)
    (represents_congr (.eqRefl _) (equal_refl _) (one_mul E)
      (represents_rescale _ _ one E (ofGaussian_represents b one (le_refl _))))
  have eq : Γ ⊢[PRAAx] zabs (im s)*zabs (im s) ≐
      (zabs v+E)*(zabs v+E) := by
    have sign2 := sign_square _ (flag_bit (Γ := Γ) J)
    have cross : ZT.toZ Γ (sign (flag J))*ZT.toZ Γ v = 𝔞(zabs v) := negative_bit_sign v
    apply deriveNat
    rw [zabs_sq,im_add,im_scale,im_plane]
    have vsq := zabs_sq (Γ := Γ) v
    ipra_simps
    linear_combination 𝔞(E)^2 * sign2 + 2*𝔞(E)*cross - vsq
  have sq : Γ ⊢[PRAAx] le (zabs (im s)*zabs (im s)) (normSq s) := le_add_left _ _
  exact lower_from_representation _ _ _ _ _ he (le_refl one) sum
    (le_congr (by ipra_ring) (by ipra_ring)
      (le_trans (sq_le_sq (le_add_left E (zabs v))) (le_congr eq (.eqRefl _) sq)))

theorem square_of_residual (h : Γ ⊢[PRAAx] bounded (qadd (qmul J J) qone) A B) :
    Γ ⊢[PRAAx] distanceBounded (qmul J J) (qnegative qone) A B := by
  have e : Γ ⊢[PRAAx] qadd (qmul J J) qone ≐ qsub (qmul J J) (qnegative qone) := by
    ipra_gauss_eq
  exact bound_congr e (.eqRefl _) (.eqRefl _) h

/-- The sign bit alone suffices, even when the error radius is large. -/
theorem close (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] distanceBounded (qmul J J) (qnegative qone) A B) :
    Γ ⊢[PRAAx] distanceBounded J (choice (flag J) imaginaryPoint) A B :=
  distance_congr (.eqRefl _) (root_eq (flag_bit J)) (.eqRefl _) (.eqRefl _)
    (GaussianRationalSquareCancellation.cancel_square _ _ _ _ hB (opposite_lower J)
      (distance_congr (.eqRefl _) (root_square (flag_bit J)).eqSymm (.eqRefl _) (.eqRefl _) h))

#print axioms subst_root
#print axioms subst_flag
#print axioms subst_choice
#print axioms flag_bit
#print axioms choice_zero
#print axioms choice_one
#print axioms square_of_residual
#print axioms close

open GaussianRationalConjugation (point_add point_mul point_embed)
open GaussianRationalHorner (canonical)
open GaussianRationalRoundedPower (distance_mul_left)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr)
open GaussianTranslatedNonconstant (recode recode_eq)
open RationalGaussianEmbedding (embed coordinates_bound)

variable {z C D : PTm n}

/-- Horner evaluation of the real linear polynomial Im(z) X + Re(z). -/
def interpolate (z J : PTm n) := qadd (qmul (embed (sndT z)) J) (embed (fstT z))

ipra_subst interpolate [GaussianRationalHorner.subst_qadd,GaussianRationalHorner.subst_qmul,
  RationalGaussianEmbedding.subst_embed]

theorem interpolate_choice (z : PTm n) (h : Γ ⊢[PRAAx] bit ε) :
    Γ ⊢[PRAAx] interpolate z (choice ε imaginaryPoint) ≐ choice ε (recode z) := by
  ipra_cases h as [p,m]
  · ipra_rw [p,choice_zero,choice_zero] using [subst_interpolate,subst_choice]
    exact GaussianRationalCartesian.coordinates z
  · ipra_rw [m,choice_one,choice_one] using [subst_interpolate,subst_choice]
    exact ipra_chain [← qadd_congr (qmul_congr (point_embed (sndT z)) (.eqRefl _)) (point_embed (fstT z)),
      ← qadd_congr (point_mul _ _) (.eqRefl _), ← point_add _ _,
      GaussianRationalConjugation.point_congr (GaussianRationalCartesian.coordinates z)]

private theorem increment (z x y : PTm n) :
    Γ ⊢[PRAAx] qsub (interpolate z x) (interpolate z y) ≐
      qsub (qmul (embed (sndT z)) x) (qmul (embed (sndT z)) y) := by
  unfold interpolate
  ipra_gauss_eq

/-- Both embeddings use the same coefficients. The factor C/D bounds
the absolute value of the scalar whose conjugate is being selected. -/
theorem interpolate_close (hD : Γ ⊢[PRAAx] le one D)
    (hz : Γ ⊢[PRAAx] bounded z C D) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] distanceBounded (qmul J J) (qnegative qone) A B) :
    Γ ⊢[PRAAx] distanceBounded (interpolate z J) (choice (flag J) (recode z)) (C*A) (D*B) := by
  refine distance_congr (.eqRefl _) (interpolate_choice z (flag_bit J)) (.eqRefl _) (.eqRefl _) ?_
  exact bound_congr (increment z _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_mul_left hD hB (coordinates_bound hD hz).andE₂ (close hB h))

/-- Scalars in the closed unit disk preserve the sample error. -/
theorem interpolate_unit (hc : Γ ⊢[PRAAx] canonical z) (hz : Γ ⊢[PRAAx] bounded z one one)
    (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] distanceBounded (qmul J J) (qnegative qone) A B) :
    Γ ⊢[PRAAx] distanceBounded (interpolate z J) (choice (flag J) z) A B := by
  have e := interpolate_close (le_refl one) hz hB h
  ipra_rw [recode_eq _ hc,one_mul,one_mul] at e using [subst_choice,GaussianRationalMetric.subst_distanceBounded]
  exact e

#print axioms subst_interpolate
#print axioms interpolate_choice
#print axioms interpolate_close
#print axioms interpolate_unit

end LeanProofs.IPRA.Analysis.GaussianImaginaryBranch
