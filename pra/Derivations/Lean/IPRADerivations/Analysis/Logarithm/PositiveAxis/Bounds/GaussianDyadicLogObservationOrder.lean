import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.DyadicLogBound
import IPRADerivations.Analysis.Names.Order.GaussianNamedRealOrderEnvelope
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalSumConstants
import IPRADerivations.Core.BinderTactics

/-! # A dyadic logarithmic upper reference for a finite harmonic observation -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianDyadicLogObservationOrder

open_ipra
open GaussianEuclideanDistanceName (fraction fraction_order)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianPositiveRationalLogarithm (logF data name_regular source sample)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNamedPositiveExponentialOrder (realOrder scalar_coordinate_distance)
open GaussianRationalHorner (positive_product)
open GaussianRationalSyntheticBounds (add_monotone)
open RationalArgmin (rationalLE transitive reflexive rationalLE_congr)
open RationalArithmetic (add multiply negative)
open RationalNormalForm (wellFormed)
open RationalAlgebra (add_congr multiply_congr add_associative add_commutative multiply_add multiply_commutative)
open RationalHalfNinthProductLower (add_negative_cancel)
open RationalConvexEndpointBudget (order_of_upper)
open LeanProofs.IPRA.AnalyticNumberTheory.GRH.CountedDiskDyadicLog (logTwo scaled logTwo_lower dyadic_lower same_fraction_add)
open RationalGaussianEmbedding (embed)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def errorNumerator (m : PTm n) : PTm n := num 4+two*succ m
def clock (m : PTm n) : PTm n := two*(errorNumerator m+one)
def upperReference (m : PTm n) : PTm n := pw two (succ m)

ipra_subst errorNumerator
ipra_subst clock
ipra_subst upperReference

private theorem scaled_succ (m x : PTm n) (hx : Γ ⊢[PRAAx] wellFormed x) :
    Γ ⊢[PRAAx] scaled (succ m) x ≐ add (scaled m x) x := by
  have b : Γ ⊢[PRAAx] add (fraction m one) (fraction one one) ≐ fraction (succ m) one :=
    (RationalSumConstants.count_add m one).eqTrans
      (RationalNonnegativePowers.fraction_congr (succ_eq_add_one m).eqSymm (.eqRefl _))
  exact (multiply_commutative _ x).eqTrans ((multiply_congr (.eqRefl x) b.eqSymm).eqTrans
    ((multiply_add x _ _).eqTrans
      (add_congr (multiply_commutative x _) (RationalSumConstants.multiply_one_right x hx))))

private theorem cancel_added (a b c : PTm n) (ha : Γ ⊢[PRAAx] wellFormed a)
    (hb : Γ ⊢[PRAAx] wellFormed b) (h : Γ ⊢[PRAAx] rationalLE (add a c) (add b c)) :
    Γ ⊢[PRAAx] rationalLE a b :=
  rationalLE_congr (add_negative_cancel a c ha) (add_negative_cancel b c hb)
    (add_monotone _ _ _ _ h (reflexive (negative c)))

theorem reference_source (m : PTm n) : Γ ⊢[PRAAx] source (upperReference m) one :=
  .andI (unit_positive (succ m)) (le_refl one)

/-- A single extra dyadic step pays the harmonic observation at clock `p`
and leaves enough margin for the subsequent named logarithm transport. -/
theorem padded_sample_le (a m p : PTm n) (hp : Γ ⊢[PRAAx] le (clock m) p)
    (h : Γ ⊢[PRAAx] rationalLE a (scaled m (logTwo p))) :
    Γ ⊢[PRAAx] rationalLE (add a (fraction one (unit p))) (fstT (sample p (upperReference m) one)) := by
  let L := logTwo p
  let E := errorNumerator m
  let U := unit p
  let z := sample p (upperReference m) one
  have hU := unit_positive (Γ := Γ) p
  have room : Γ ⊢[PRAAx] le (two*(E+one)) U :=
    le_trans hp (le_trans (le_succ_self p) (RationalClosure.succ_le_two_pow p))
  have lower := transitive
    (fraction_order (E+one) U one two hU Common.one_le_two (le_congr (.eqRefl _) (one_mul _).eqSymm room))
    (logTwo_lower p)
  have raw := add_monotone _ _ _ _ h lower
  have wfL : Γ ⊢[PRAAx] wellFormed L := RationalHarmonicInterval.common_canonical _ _ _ _
  have right : Γ ⊢[PRAAx] le (one*pw two (succ m)) (upperReference m) :=
    le_congr (one_mul _).eqSymm (.eqRefl _) (le_refl _)
  have cmp := transitive (rationalLE_congr (.eqRefl _) (scaled_succ m L wfL).eqSymm raw)
    (dyadic_lower p (upperReference m) one (succ m) (reference_source m) right)
  have frac := (same_fraction_add one E U hU).eqTrans
    (RationalNonnegativePowers.fraction_congr (add_comm one E) (.eqRefl _))
  have ass := (add_associative a (fraction one U) (fraction E U)).eqTrans (add_congr (.eqRefl a) frac)
  exact cancel_added _ (fstT z) (fraction E U) (RationalArithmetic.add_guard _ _)
    (GaussianPositiveRationalLogarithm.sample_canonical p _ _).andE₂.andE₁
    (rationalLE_congr ass.eqSymm (.eqRefl _) cmp)

/-- The finite upper comparison against a scaled harmonic sample induces a
native order against the actual logarithm of the next dyadic power. -/
theorem order_to_reference (a m p : PTm n)
    (ha : Γ ⊢[PRAAx] wellFormed a) (hp : Γ ⊢[PRAAx] le (clock m) p)
    (h : Γ ⊢[PRAAx] rationalLE a (scaled m (logTwo p))) :
    Γ ⊢[PRAAx] realOrder constantF logF (embed a) (data (upperReference m) one) := by
  apply GaussianNamedRealOrderEnvelope.order_from_envelope _ _ _ _ one
    (constant_regular _) (name_regular _ _ (reference_source m))
  have start := padded_sample_le a m p hp h
  ipra_enter with [ss := start, aCanonical := ha]
  let Δ := Γ.map Fm.shift
  let sh (v : PTm n) := Syn.shift v
  let q : PTm (n+1) := var 0
  let P := sh p
  let A := sh a
  let X := upperReference (sh m)
  let vr := data X one
  let R := fstT (sample q X one)
  let U := unit P
  let V := unit q
  have hU := unit_positive (Γ := Δ) P
  have hV := unit_positive (Γ := Δ) q
  have hUV := positive_product _ _ hU hV
  have ss' : Δ ⊢[PRAAx] rationalLE (add A (fraction one U)) (fstT (sample P X one)) := by
    simpa [A, P, U, X, sh, Syn.shift, sample, one, GaussianPositiveRationalLogarithm.subst_data] using ss
  have reg := name_regular (Γ := Δ) X one (reference_source (sh m))
  have metric := GaussianNameEquivalence.point_at logF vr P q reg
  have raw := RationalValueBounds.upper_of_radius _ _ _ _
    (scalar_coordinate_distance _ _ _ _ hUV metric)
  have adjusted := RationalValueBounds.upper_order_left _ _ _ _ _ ss' raw
  have approx := order_of_upper _ _ _ _ hUV adjusted
  have frac : Δ ⊢[PRAAx] add (fraction one V) (fraction one U) ≐ fraction (U+V) (U*V) := by
    have rep := RationalRepresentations.represents_add (Γ := Δ) _ _ _ _ _ _
      (GaussianEuclideanDistanceName.fraction_represents one V hV)
      (GaussianEuclideanDistanceName.fraction_represents one U hU)
    apply RationalFiniteSum.canonical_equal _ _ _ _ (V*U) (U*V)
      (RationalArithmetic.add_guard _ _) (RationalNormalForm.normalize_well_formed _ _ hUV)
      rep (GaussianEuclideanDistanceName.fraction_represents _ _ hUV)
      (positive_product _ _ hV hU) hUV
    apply ZT.derive
    simp [ZT.toZ_add, ZT.toZ_mul, ZT.toZ_ofNat, Q.mk_add, Q.mk_mul, map_add, map_mul]
    ring
  have read := (add_associative R (fraction one V) (fraction one U)).eqTrans (add_congr (.eqRefl R) frac)
  have le : Δ ⊢[PRAAx] rationalLE A (add R (fraction one V)) :=
    cancel_added A _ _ aCanonical (RationalArithmetic.add_guard _ _)
      (rationalLE_congr (.eqRefl _) read.eqSymm approx)
  have upper := RationalConvexEndpointBudget.upper_of_add_order A R one V hV le
  have embed_read : Δ ⊢[PRAAx] fstT (ap2 constantF q (embed A)) ≐ A :=
    (congrFst (constant_at q (embed A))).eqTrans ((fst_pair _ _).eqTrans
      (RationalNormalForm.normalize_fixed_point _ aCanonical))
  simpa [GaussianNamedRealOrderEnvelope.envelope, A, R, V, X, q, sh, Syn.shift, sample, one,
    GaussianPositiveRationalLogarithm.subst_data] using
    RationalValueBounds.upper_congr embed_read.eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) upper

#print axioms padded_sample_le
#print axioms order_to_reference

end LeanProofs.IPRA.Analysis.GaussianDyadicLogObservationOrder
