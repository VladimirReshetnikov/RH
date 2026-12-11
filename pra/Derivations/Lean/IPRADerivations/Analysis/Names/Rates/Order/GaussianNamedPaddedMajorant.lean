import IPRADerivations.Analysis.Names.Rates.Order.GaussianNamedPositiveMajorant
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.GaussianRationalAxisMajorant
import IPRADerivations.Core.IntCertificates

/-!
# A positive row majorant for a named inequality with sampling error

The independent-clock order contributes one unit of observation error.
A bound for the common-clock surrogate and its discrepancy then supplies
an explicit nonnegative rational majorant for the original quantity.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNamedPaddedMajorant

open_ipra
open GaussianRationalAxisMajorant (dominates pad pad_representation)
open GaussianRationalSumMajorant (from_representation)
open GaussianNamedPositiveMajorant (constant_lower_at)
open GaussianNamedPositiveExponentialOrder (realOrder scalar_coordinate_distance)
open GaussianGammaCanonicalExponent (constantF)
open GaussianDominantPairAlgebra (radiusPoint)
open GaussianNonnegativePowerUpper (radius_real_represents)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalHorner (qzero positive_product)
open RationalValueBounds (upper upper_congr upper_triangle upper_triangle_same upper_of_radius)
open RationalGaussianEmbedding (axis_add embed_axis scalarZero scalar_zero_represents)
open RationalSupMetric (denominatorOf)
open GaussianPositiveRealArithmetic (numerator)
open PolynomialBisection (slack)

variable {n : ℕ} {Γ : List (Fm PTm n)}
local notation "𝔞" t:max => Groth.ι (IPRA.Q.mk Γ t)

private theorem cleared_radius_upper (A B C D : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (h : Γ ⊢[PRAAx] upper (fstT (radiusPoint A B)) scalarZero C D) :
    Γ ⊢[PRAAx] le (A*D) (C*B) := by
  let l := RationalRepresentedUpper.left (ZT.ofNat A) one D
  let r := RationalRepresentedUpper.right (ZT.ofNat zero) B one C D
  have signed := RationalRepresentedUpper.to_signed _ _ _ _ B one C D
    (radius_real_represents A B hB) (scalar_zero_represents one) h
  have value : ZT.toZ Γ l + 𝔞(slack l r) = ZT.toZ Γ r := zle_toZ signed
  have lhs : ZT.toZ Γ l = 𝔞(A*D) := by
    simp [l, RationalRepresentedUpper.left, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul]
  have rhs : ZT.toZ Γ r = 𝔞(C*B) := by
    simp [r, RationalRepresentedUpper.right, ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul]
  rw [lhs, rhs] at value
  exact le_of_eq_add (d := slack l r) (deriveNat (by simp only [Q.mk_add, map_add]; exact value.symm))

/-- One unit of order-observation error is added to the surrogate's sampling radius. -/
theorem dominated_at (f : PR 2) (x z v q A B J p : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] bounded z A B)
    (ho : Γ ⊢[PRAAx] realOrder constantF f (radiusPoint A B) x)
    (near : Γ ⊢[PRAAx] distanceBounded (ap2 f p x) v J (unit p))
    (hq : Γ ⊢[PRAAx] dominates v q) :
    Γ ⊢[PRAAx] dominates z (pad q (succ J) (unit p)) := by
  let D := unit p
  let E := denominatorOf (fstT q)
  let C := numerator (fstT q)
  let P := succ J
  have hD : Γ ⊢[PRAAx] le one D := unit_positive p
  have hE : Γ ⊢[PRAAx] le one E := RationalArgmin.denominator_positive _
  have ord := constant_lower_at f (radiusPoint A B) x p ho
  have observed := upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ J D hD near)
  have via : Γ ⊢[PRAAx] upper (fstT (radiusPoint A B)) (fstT v) P D :=
    upper_congr (.eqRefl _) (.eqRefl _) (by dsimp only [P]; ipra_ring) (.eqRefl _)
      (upper_triangle_same hD ord observed)
  have disk := (GaussianReconstructionRoots.distance_zero_iff v C E hE).iffMpr hq.andE₂.andE₂
  have center : Γ ⊢[PRAAx] upper (fstT v) scalarZero C E :=
    upper_congr (.eqRefl _) RationalGaussianRealPart.real_zero (.eqRefl _) (.eqRefl _)
      (upper_of_radius _ _ _ _ (scalar_coordinate_distance v qzero C E hE disk))
  have ratio := cleared_radius_upper A B (P*E+C*D) (D*E) hB
    (upper_triangle _ _ _ _ _ _ _ via center)
  have hED := positive_product E D hE hD
  have repr := pad_representation q P D hD hq.andE₂.andE₁
  have pay : Γ ⊢[PRAAx] bounded z (C*D+P*E) (E*D) :=
    bounded_radius_mono _ _ _ _ _ hB hED (le_congr (by ipra_ring) (by ipra_ring) ratio) hz
  exact .andI (axis_add _ _ hq.andE₁ (embed_axis _))
    (from_representation _ _ _ _ hED
      (GaussianRationalL1.nonnegative_of_representation _ _ _ hED repr) repr pay)

#print axioms dominated_at

end LeanProofs.IPRA.Analysis.GaussianNamedPaddedMajorant
