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
open GaussianDominantPairAlgebra (radiusPoint radiusNumerator radius_represents)
open GaussianNonnegativePowerUpper (radius_real_represents)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same)
open GaussianNameArithmetic (multiplyF multiplyData multiplyModulus multiply_at)
open GaussianNameEquivalence (point_at_later)
open GaussianEuclideanDistanceName (pointCN)
open GaussianRationalHorner (qzero qmul positive_product)
open RationalValueBounds (upper upper_congr upper_triangle upper_triangle_same upper_of_radius upper_mono)
open RationalGaussianEmbedding (axis_add axis_multiply embed embed_axis scalarZero scalar_zero_represents)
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

private theorem comparison (f : PR 2) (x v q A B J p : PTm n)
    (hB : Γ ⊢[PRAAx] le one B)
    (ho : Γ ⊢[PRAAx] realOrder constantF f (radiusPoint A B) x)
    (near : Γ ⊢[PRAAx] distanceBounded (ap2 f p x) v J (unit p))
    (hq : Γ ⊢[PRAAx] dominates v q) :
    let D := unit p
    let E := denominatorOf (fstT q)
    let C := numerator (fstT q)
    Γ ⊢[PRAAx] le (A*(E*D)) ((C*D+succ J*E)*B) := by
  intro D E C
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
  exact le_congr (by ipra_ring) (by dsimp only [P]; ipra_ring) ratio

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
  have hED := positive_product E D hE hD
  have repr := pad_representation q P D hD hq.andE₂.andE₁
  have pay : Γ ⊢[PRAAx] bounded z (C*D+P*E) (E*D) :=
    bounded_radius_mono _ _ _ _ _ hB hED (comparison f x v q A B J p hB ho near hq) hz
  exact .andI (axis_add _ _ hq.andE₁ (embed_axis _))
    (from_representation _ _ _ _ hED
      (GaussianRationalL1.nonnegative_of_representation _ _ _ hED repr) repr pay)

def scaledPad (q L J D : PTm n) : PTm n :=
  qmul (pad q J D) (embed (GaussianEuclideanDistanceName.fraction L one))
ipra_subst scaledPad

/-- A positive branch factor multiplies the entire padded majorant. -/
theorem dominated_scaled_at (f : PR 2) (x z v q A B L J p : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le one L)
    (hz : Γ ⊢[PRAAx] bounded z A B)
    (ho : Γ ⊢[PRAAx] realOrder constantF f (radiusPoint A (L*B)) x)
    (near : Γ ⊢[PRAAx] distanceBounded (ap2 f p x) v J (unit p))
    (hq : Γ ⊢[PRAAx] dominates v q) :
    Γ ⊢[PRAAx] dominates z (scaledPad q L (succ J) (unit p)) := by
  let D := unit p
  let E := denominatorOf (fstT q)
  let C := numerator (fstT q)
  let P := succ J
  let R := C*D+P*E
  let w := pad q P D
  let c := GaussianEuclideanDistanceName.fraction L one
  have hD : Γ ⊢[PRAAx] le one D := unit_positive p
  have hE : Γ ⊢[PRAAx] le one E := RationalArgmin.denominator_positive _
  have hED := positive_product E D hE hD
  have repr : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT w) (ZT.ofNat R) (E*D) :=
    pad_representation q P D hD hq.andE₂.andE₁
  have pay : Γ ⊢[PRAAx] bounded z (R*L) (E*D) :=
    bounded_radius_mono _ _ _ _ _ hB hED
      (le_congr (.eqRefl _) (by dsimp only [R, C, D, E, P]; ipra_ring) (comparison f x v q A (L*B) J p
        (positive_product L B hL hB) ho near hq)) hz
  have product := RationalRepresentations.represents_multiply (fstT w) c (ZT.ofNat R) (ZT.ofNat L) (E*D) one
    repr (GaussianEuclideanDistanceName.fraction_represents L one (le_refl one))
  have representation : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT (scaledPad q L P D)) (ZT.ofNat (R*L)) (E*D) := by
    apply GaussianRationalHorner.scalar_congr (RationalGaussianRealPart.real_product w c).eqSymm
      ?_ (Common.mul_one_right _) product
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
  have axis := axis_add q _ hq.andE₁ (embed_axis (GaussianEuclideanDistanceName.fraction P D))
  exact .andI (axis_multiply _ _ axis (embed_axis c))
    (from_representation _ _ _ _ hED
      (GaussianRationalL1.nonnegative_of_representation _ _ _ hED representation) representation pay)

def productClock (f g : PR 2) (x y p₀ pᵣ : PTm n) : PTm n :=
  GaussianFastValueCut.exponent (multiplyModulus f g x y) (p₀+pᵣ)

def timedPad (q M H L J D : PTm n) : PTm n :=
  qmul (pad q J D) (embed (GaussianEuclideanDistanceName.fraction (M*L) H))

ipra_subst productClock
ipra_subst timedPad

theorem timed_pad_radius (q M H L J D : PTm n) (hH : Γ ⊢[PRAAx] le one H) :
    Γ ⊢[PRAAx] timedPad q M H L J D ≐ qmul (radiusPoint (M*L) H) (pad q J D) := by
  let x := GaussianEuclideanDistanceName.fraction (M*L) H
  have read := RationalGaussianEmbedding.embed_from_representation x _ H
    (GaussianEuclideanDistanceName.fraction_represents (M*L) H hH)
  have equality : Γ ⊢[PRAAx] embed x ≐ radiusPoint (M*L) H :=
    GaussianRationalHorner.canonical_unique _ _ (radiusNumerator (M*L)) H
      (RationalGaussianEmbedding.embed_canonical x) (GaussianRationalHorner.ofGaussian_canonical _ _ hH)
      hH read (radius_represents (M*L) H hH)
  exact (GaussianRationalSyntheticDivision.qmul_congr (.eqRefl _) equality).eqTrans
    (GaussianRationalPowerAlgebra.qmul_commutative _ _)

/-- The time radius is retained as an exact outer scalar. At the earlier
reciprocal clock, two units pay the retiming of the reciprocal sample
and one unit pays the observation of the product order. -/
theorem dominated_timed_at (f g : PR 2) (x y z v q A B L J M H p₀ pᵣ : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (hL : Γ ⊢[PRAAx] le one L) (hH : Γ ⊢[PRAAx] le one H)
    (timePays : Γ ⊢[PRAAx] le H (M*unit p₀))
    (regular : Γ ⊢[PRAAx] pointCN g y)
    (time : Γ ⊢[PRAAx] bounded (ap2 f (productClock f g x y p₀ pᵣ) x) M H)
    (hz : Γ ⊢[PRAAx] bounded z A B)
    (ho : Γ ⊢[PRAAx] realOrder constantF (multiplyF f g) (radiusPoint A (L*B)) (multiplyData f g x y))
    (near : Γ ⊢[PRAAx] distanceBounded (ap2 g pᵣ y) v J (unit pᵣ))
    (hq : Γ ⊢[PRAAx] dominates v q) :
    Γ ⊢[PRAAx] dominates z (timedPad q M H L (J+num 3) (unit pᵣ)) := by
  let p := p₀+pᵣ
  let d := productClock f g x y p₀ pᵣ
  let t := ap2 f d x
  let o := ap2 (multiplyF f g) p (multiplyData f g x y)
  let w := qmul t v
  let D := unit pᵣ
  let E := denominatorOf (fstT q)
  let C := numerator (fstT q)
  let P := J+num 3
  let R := C*D+P*E
  have hD : Γ ⊢[PRAAx] le one D := unit_positive pᵣ
  have hE : Γ ⊢[PRAAx] le one E := RationalArgmin.denominator_positive _
  have hHD := positive_product H D hH hD
  have hHE := positive_product H E hH hE
  have later : Γ ⊢[PRAAx] le pᵣ d :=
    le_trans (le_add_left _ _) (le_add_right _ _)
  have shifted := distance_triangle_same _ _ _ _ _ _ hD
    (point_at_later g y pᵣ d regular later) near
  have productNear := GaussianRationalRoundedPower.distance_mul_left hH hD time shifted
  have exactSample : Γ ⊢[PRAAx] o ≐ qmul t (ap2 g d y) :=
    (multiply_at f g x y p).eqTrans (GaussianExponentialReference.recode_fixed _
      (GaussianRationalHorner.qmul_canonical _ _))
  have approx : Γ ⊢[PRAAx] upper (fstT o) (fstT w) (M*(two+J)) (H*D) :=
    upper_of_radius _ _ _ _ (scalar_coordinate_distance _ _ _ _ hHD
      (distance_congr exactSample.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) productNear))
  have clockUnits : Γ ⊢[PRAAx] unit p ≐ unit p₀*D := pw_add _ _ _
  have allowance : Γ ⊢[PRAAx] upper (fstT (radiusPoint A (L*B))) (fstT o) M (H*D) := by
    refine upper_mono _ _ _ _ _ _ (unit_positive p) (constant_lower_at _ _ _ p ho) ?_
    have widened := mul_le_mul_right D timePays
    exact le_congr (by ipra_ring) ((by ipra_ring : Γ ⊢[PRAAx] (M*unit p₀)*D ≐ M*(unit p₀*D)).eqTrans
      (congrMul (.eqRefl _) clockUnits.eqSymm)) widened
  have first : Γ ⊢[PRAAx] upper (fstT (radiusPoint A (L*B))) (fstT w) (M*P) (H*D) :=
    upper_congr (.eqRefl _) (.eqRefl _) (by dsimp only [P]; ipra_ring) (.eqRefl _)
      (upper_triangle_same hHD allowance approx)
  have wNorm := GaussianRationalReciprocal.bounded_product t v M H C E hH hE time hq.andE₂.andE₂
  have wDisk := (GaussianReconstructionRoots.distance_zero_iff w (M*C) (H*E) hHE).iffMpr wNorm
  have second : Γ ⊢[PRAAx] upper (fstT w) scalarZero (M*C) (H*E) :=
    upper_congr (.eqRefl _) RationalGaussianRealPart.real_zero (.eqRefl _) (.eqRefl _)
      (upper_of_radius _ _ _ _ (scalar_coordinate_distance w qzero _ _ hHE wDisk))
  have original := cleared_radius_upper A (L*B) (M*P*(H*E)+M*C*(H*D)) ((H*D)*(H*E))
    (positive_product L B hL hB) (upper_triangle _ _ _ _ _ _ _ first second)
  have relation : Γ ⊢[PRAAx] le (A*((E*D)*H)) ((R*(M*L))*B) := by
    apply Common.mul_cancel_le (c := H) hH
    exact le_congr (by ipra_ring) (by dsimp only [R]; ipra_ring) original
  have hED := positive_product E D hE hD
  have hDen := positive_product (E*D) H hED hH
  have bound := bounded_radius_mono z A B (R*(M*L)) ((E*D)*H) hB hDen relation hz
  let b := pad q P D
  let scalar := GaussianEuclideanDistanceName.fraction (M*L) H
  have repr : Γ ⊢[PRAAx] RationalArithmetic.represents (fstT b) (ZT.ofNat R) (E*D) :=
    pad_representation q P D hD hq.andE₂.andE₁
  have product := RationalRepresentations.represents_multiply (fstT b) scalar (ZT.ofNat R) (ZT.ofNat (M*L)) (E*D) H
    repr (GaussianEuclideanDistanceName.fraction_represents (M*L) H hH)
  have representation : Γ ⊢[PRAAx] RationalArithmetic.represents
      (fstT (timedPad q M H L P D)) (ZT.ofNat (R*(M*L))) ((E*D)*H) := by
    apply GaussianRationalHorner.scalar_congr (RationalGaussianRealPart.real_product b scalar).eqSymm
      ?_ (.eqRefl _) product
    apply ZT.derive
    simp only [ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_mul, map_mul]
  have axis := axis_add q _ hq.andE₁ (embed_axis (GaussianEuclideanDistanceName.fraction P D))
  exact .andI (axis_multiply _ _ axis (embed_axis scalar))
    (from_representation _ _ _ _ hDen
      (GaussianRationalL1.nonnegative_of_representation _ _ _ hDen representation) representation bound)

#print axioms dominated_at
#print axioms dominated_scaled_at
#print axioms dominated_timed_at

end LeanProofs.IPRA.Analysis.GaussianNamedPaddedMajorant
