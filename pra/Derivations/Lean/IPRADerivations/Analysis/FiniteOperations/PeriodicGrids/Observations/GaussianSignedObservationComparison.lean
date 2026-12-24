import IPRADerivations.Analysis.FiniteOperations.PeriodicGrids.Observations.GaussianSignedObservationReadback
import IPRADerivations.Analysis.Gamma.Names.Symmetry.GaussianGammaRealValues
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianCoordinateRadius
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentations
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalUpperRepresentation
import IPRADerivations.Core.IntegerBounds

/-! # One-sided comparison of signed observations at independent scales

An observation within 1/D of a point below the reference in real
projection can be rounded on a different grid from the reference.
The observation and the two roundings cost at most 3/D together. -/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace LeanProofs.IPRA.Analysis.GaussianSignedObservationComparison

open_ipra
open GaussianCoordinateRadius (coordinates)
open GaussianGammaRealValues (projection projection_distance projection_represents)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono_den distance_symmetric)
open GaussianRationalHorner
  (canonical_unique ofGaussian_canonical ofGaussian_represents positive_product qadd scalar_congr)
open GaussianRationalL1 (rawDen rawGaussian raw_den_positive raw_represents)
open GaussianRationalMetric (distanceBounded)
open GaussianSignedObservationGrid (rounded realPoint)
open GaussianSignedObservationReadback (realProjection rounded_distance)
open RationalArgmin (rationalLE rationalLE_congr denominator_positive)
open RationalGaussianEmbedding (embed_canonical native)
open RationalGaussianRealPart (real_add)
open RationalRepresentations (represents_add represents_self)
open RationalUpperRepresentation (upper_from_representations)
open RationalValueBounds (upper upper_of_radius upper_triangle_same upper_mono_one upper_order_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The metric real projection agrees with the projection used by the
original signed lattice rounding. -/
theorem projection_readback (z : PTm n) :
    Γ ⊢[PRAAx] projection z ≐ realProjection z := by
  let R := native (ComplexLogarithmRemainder.re (rawGaussian z))
  let D := rawDen z
  have hD : Γ ⊢[PRAAx] le one D := raw_den_positive z
  exact canonical_unique _ _ R D (embed_canonical _) (ofGaussian_canonical _ _ hD) hD
    (projection_represents z (rawGaussian z) D (raw_represents z)) (ofGaussian_represents R D hD)

/-- The embedded signed lattice point has the specified real coordinate. -/
theorem represented (a : ZT n) (F : PTm n) (hF : Γ ⊢[PRAAx] le one F) :
    Γ ⊢[PRAAx] RationalArithmetic.represents (fstT (realPoint a F)) a F :=
  scalar_congr (.eqRefl _) (by
    apply ZT.derive
    simp only [ComplexLogarithmRemainder.eval_re_code]) (.eqRefl _)
    (ofGaussian_represents (ComplexLogarithmRemainder.code a (ZT.ofNat zero)) F hF).andE₁

/-- Rounding onto a grid of denominator F costs at most 1/D when D ≤ F. -/
theorem rounding (a F D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (hf : Γ ⊢[PRAAx] le D F) :
    Γ ⊢[PRAAx] distanceBounded (realPoint (rounded a F) F) (projection a) one D :=
  distance_congr (.eqRefl _) (projection_readback a).eqSymm (.eqRefl _) (.eqRefl _)
    (distance_radius_mono_den hd hf (rounded_distance a F (le_trans hd hf)))

/-- Adding the radius to the projected reference gives an upper
bound on the real projection of every point in the ball. -/
theorem upward (a z C D : PTm n) (hd : Γ ⊢[PRAAx] le one D)
    (near : Γ ⊢[PRAAx] distanceBounded a z C D) :
    Γ ⊢[PRAAx] rationalLE (fstT (projection z))
      (fstT (qadd (projection a) (realPoint (ZT.ofNat C) D))) := by
  have move := projection_distance z a C D hd (distance_symmetric _ _ _ _ hd near)
  have bound := upper_of_radius _ _ _ _ (coordinates _ _ _ _ hd move).andE₁
  have cmp := upper_from_representations _ _ _ _ _ _ _ _ (represents_self _) (represents_self _) bound
  refine rationalLE_congr (.eqRefl _) (real_add _ _).eqSymm ?_
  refine RationalArithmetic.order_of_representations _ _ _ _ _ _ (represents_self _)
    (represents_add _ _ _ _ _ _ (represents_self _) (represented (ZT.ofNat C) D hd))
    (denominator_positive _) (positive_product _ _ (denominator_positive _) hd) ?_
  ipra_zle zsl cmp

/-- The two signed lattice values satisfy a one-sided error bound
of 1/B whenever 3B ≤ D. The two grid denominators need only cover D. -/
theorem signed (a z y F G D B : PTm n)
    (hd : Γ ⊢[PRAAx] le one D) (hf : Γ ⊢[PRAAx] le D F) (hg : Γ ⊢[PRAAx] le D G)
    (hb : Γ ⊢[PRAAx] le (num 3*B) D)
    (near : Γ ⊢[PRAAx] distanceBounded z y one D)
    (order : Γ ⊢[PRAAx] rationalLE (fstT (projection z)) (fstT (projection a))) :
    let x := rounded y F
    let w := rounded a G
    Γ ⊢[PRAAx] le (B*(F*w.neg+G*x.pos)) (B*(G*x.neg+F*w.pos)+F*G) := by
  intro x w
  have coord (u v : PTm n) (h : Γ ⊢[PRAAx] distanceBounded u v one D) :
      Γ ⊢[PRAAx] upper (fstT u) (fstT v) one D :=
    upper_of_radius _ _ _ _ (coordinates _ _ _ _ hd h).andE₁
  have first := coord _ _ (rounding y F D hd hf)
  have mid := coord _ _ (projection_distance y z _ _ hd (distance_symmetric _ _ _ _ hd near))
  have last := coord _ _ (distance_symmetric _ _ _ _ hd (rounding a G D hd hg))
  have both := upper_triangle_same hd (upper_order_right _ _ _ _ _ (upper_triangle_same hd first mid) order) last
  have obs := upper_mono_one (D := B) hd (by ipra_le sl hb) both
  have cmp := upper_from_representations _ _ F G one B ⟨x.pos,x.neg⟩ ⟨w.pos,w.neg⟩
    (represented x F (le_trans hd hf)) (represented w G (le_trans hd hg)) obs
  apply ZT.le_of_ofNat_le
  ipra_zle zsl cmp

#print axioms projection_readback
#print axioms represented
#print axioms rounding
#print axioms upward
#print axioms signed

end LeanProofs.IPRA.Analysis.GaussianSignedObservationComparison
