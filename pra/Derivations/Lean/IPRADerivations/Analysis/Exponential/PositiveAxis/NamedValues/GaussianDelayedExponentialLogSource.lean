import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedExponentialCeiling
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianRealExponentialPositiveIncrement
import IPRADerivations.Analysis.Logarithm.PositiveAxis.NamedValues.GaussianNamedPositiveLogarithm
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalRepresentedUpper

/-! # An exact compact logarithm source from delayed exponential observations

The ordinary signed exponential sampler already has a compact lower
estimate. Use the existing bounded-product name with factor one to
move its query beyond that estimate's dyadic floor, retaining the
original samples and value.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianDelayedExponentialLogSource

open_ipra
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianEuclideanDistanceName (pointCN fraction fraction_represents)
open GaussianFastValueCut (exponent)
open GaussianNameEquivalence (point_at crossEquivalent)
open GaussianRadiusExponentialName (nameF input data name_regular)
open GaussianRationalDistanceOrder (distance_congr distance_at_earlier_precisions)
open GaussianRationalMetric (bounded)
open GaussianRationalSyntheticDivision (qone)
open GaussianSignedNameExponentialOrder (realSamples real_sample_at subst_realSamples)
open RationalSupMetric (denominatorOf numeratorOf)
open RationalValueBounds (upper upper_mono_den)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def compactUpper (R : PTm n) : PTm n := pw (num 3) R

def compactFloor (R : PTm n) : PTm n := two*compactUpper R

abbrev delayedF (f : PR 2) : PR 2 := GaussianBoundedConstantProductName.nameF (nameF f)

def delayedData (R x : PTm n) : PTm n := GaussianBoundedConstantProductName.data (compactFloor R) qone (data R x)

ipra_subst compactUpper [pw, subst_ap2, PTm.subst_num]
ipra_subst compactFloor [subst_compactUpper, PTm.subst_num, PTm.subst_succ, PTm.subst_zero]
ipra_subst delayedData [GaussianBoundedConstantProductName.subst_data, subst_compactFloor,
  GaussianRationalSyntheticDivision.subst_qone, GaussianRadiusExponentialName.subst_data]

private theorem floor_positive (R : PTm n) : Γ ⊢[PRAAx] le one (compactFloor R) :=
  Common.one_le_mul _ _ Common.one_le_two (pw_one_le (Common.one_le_succ (num 2)) R)

theorem delayed_exponential_at (f : PR 2) (R x p : PTm n) (fr : Γ ⊢[PRAAx] realSamples f x) :
    Γ ⊢[PRAAx] ap2 (delayedF f) p (delayedData R x) ≐ ap2 (nameF f) (exponent (compactFloor R) p) (data R x) := by
  have real := real_sample_at (nameF f) (data R x) (exponent (compactFloor R) p)
    (GaussianEulerVerticalRealSamples.original_exponential_real_samples f R x fr)
  exact (GaussianBoundedConstantProductName.sample_at (nameF f) p (compactFloor R) qone (data R x)).eqTrans
    ((GaussianRationalPowerAlgebra.qmul_commutative _ _).eqTrans
      (GaussianReciprocalHorner.qmul_one_right _ real.andE₁))

private theorem half_floor (a Z J : PTm n) (hZ : Γ ⊢[PRAAx] le one Z) (hJ : Γ ⊢[PRAAx] le (two*Z) J)
    (h : Γ ⊢[PRAAx] upper (fraction one Z) a one J) :
    Γ ⊢[PRAAx] upper (fraction one (two*Z)) a zero one := by
  let E := two*Z
  let v := numeratorOf a
  let D := denominatorOf a
  let left := RationalRepresentedUpper.left (ZT.ofNat one) D E
  let right := RationalRepresentedUpper.right v Z D one E
  have hE := Common.one_le_mul two Z Common.one_le_two hZ
  have hD := RationalArgmin.denominator_positive (Γ := Γ) a
  have h' := upper_mono_den (le_trans hE hJ) hJ h
  have ar := RationalRepresentations.represents_self (Γ := Γ) a
  have signed := RationalRepresentedUpper.to_signed _ _ (ZT.ofNat one) v Z D one E
    (fraction_represents one Z hZ) ar h'
  have budget := zle_toZ signed
  apply RationalRepresentedUpper.from_signed _ _ (ZT.ofNat one) v E D zero one hE hD
    (fraction_represents one E hE) ar
  apply PolynomialBisection.zle_scale_cancel (c := Z) hZ
  apply zle_of_toZ (PolynomialBisection.slack left right)
  dsimp only [left, right, E] at budget ⊢
  simp only [RationalRepresentedUpper.left, RationalRepresentedUpper.right, PolynomialBisection.slack,
    ZT.toZ_mul, ZT.toZ_add, ZT.toZ_ofNat] at budget ⊢
  ipra_simps
  linear_combination budget

private theorem admissible_at (f : PR 2) (R x p : PTm n)
    (hf : Γ ⊢[PRAAx] input f R x) (fr : Γ ⊢[PRAAx] realSamples f x) :
    let a := ap2 (delayedF f) p (delayedData R x)
    Γ ⊢[PRAAx] GaussianRationalHorner.canonical a ⋏
      GaussianPositiveCompactInputDecoding.source a (compactFloor R) (compactUpper R) := by
  intro a
  let E := compactFloor R
  let t := exponent E p
  let q := ap2 (nameF f) t (data R x)
  have read := delayed_exponential_at f R x p fr
  have real := real_sample_at (nameF f) (data R x) t
    (GaussianEulerVerticalRealSamples.original_exponential_real_samples f R x fr)
  have pay : Γ ⊢[PRAAx] le E (unit t) := le_trans
    (le_congr (Common.mul_one_right E) (.eqRefl _) (mul_le_mul_left E (unit_positive p)))
    (GaussianFastValueCut.query_budget E p)
  have lower := half_floor (fstT q) (compactUpper R) (unit t)
    (pw_one_le (Common.one_le_succ (num 2)) R) pay
    (GaussianRealExponentialCompactLower.original_observation_lower f t R x hf fr)
  have query := GaussianRadiusExponentialName.query_bound f R x t hf
  have majorant := GaussianPositiveExponentialMajorant.disk_bound
    (GaussianRadiusExponentialName.query f R t x) R (GaussianRadiusExponentialName.index R t) query
  have bound : Γ ⊢[PRAAx] bounded q (compactUpper R) one :=
    GaussianRationalReciprocal.bound_congr (GaussianRadiusExponentialName.sample_at f R t x).eqSymm (.eqRefl _) (.eqRefl _) majorant
  exact .andI (GaussianRationalHorner.canonical_congr read real.andE₁)
    (.andI (RationalGaussianEmbedding.axis_congr read.eqSymm real.andE₂)
      (.andI (floor_positive R)
        (.andI (RationalValueBounds.upper_congr (.eqRefl _) (congrFst read).eqSymm (.eqRefl _) (.eqRefl _) lower)
          (GaussianRationalReciprocal.bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) bound))))

private theorem delayed_regular (f : PR 2) (R x : PTm n) (hf : Γ ⊢[PRAAx] input f R x) :
    Γ ⊢[PRAAx] pointCN (delayedF f) (delayedData R x) :=
  GaussianBoundedConstantProductName.name_regular (nameF f) (compactFloor R) qone (data R x)
    (.andI (name_regular f R x hf)
      (GaussianCoefficientNameBounds.bounded_radius_mono_one (floor_positive R) GaussianRationalReciprocal.qone_bounded))

/-- Each delayed observation of the actual exponential satisfies uniform
positive lower and upper bounds, giving the existing compact logarithm input. -/
theorem delayed_exponential_source (f : PR 2) (R x : PTm n)
    (hf : Γ ⊢[PRAAx] input f R x) (fr : Γ ⊢[PRAAx] realSamples f x) :
    Γ ⊢[PRAAx] GaussianNamedPositiveLogarithm.source (delayedF f) (delayedData R x) (compactFloor R) (compactUpper R) := by
  refine .andI (delayed_regular f R x hf) (.andI (floor_positive R) (.allI ?_))
  have fs : Γ.map Fm.shift ⊢[PRAAx] input f (Syn.shift R) (Syn.shift x) := by
    simpa only [Fm.shift, Syn.shift, GaussianRadiusExponentialName.subst_input] using hf.shift
  have rs : Γ.map Fm.shift ⊢[PRAAx] realSamples f (Syn.shift x) := by
    simpa only [Fm.shift, Syn.shift, subst_realSamples] using fr.shift
  simpa only [Syn.shift, subst_delayedData, subst_compactFloor, subst_compactUpper] using
    admissible_at f (Syn.shift R) (Syn.shift x) (var 0) fs rs

/-- The change of query clock preserves the original signed exponential value. -/
theorem delayed_exponential_cross (f : PR 2) (R x : PTm n)
    (hf : Γ ⊢[PRAAx] input f R x) (fr : Γ ⊢[PRAAx] realSamples f x) :
    Γ ⊢[PRAAx] crossEquivalent (delayedF f) (nameF f) (delayedData R x) (data R x) := by
  refine .allI (.allI ?_)
  let Δ := (Γ.map Fm.shift).map Fm.shift
  let sh (a : PTm n) := Syn.shift (Syn.shift a)
  let p : PTm (n+2) := var 1
  let q : PTm (n+2) := var 0
  have fs : Δ ⊢[PRAAx] input f (sh R) (sh x) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, GaussianRadiusExponentialName.subst_input] using hf.shift.shift
  have rs : Δ ⊢[PRAAx] realSamples f (sh x) := by
    simpa only [Δ, sh, Fm.shift, Syn.shift, subst_realSamples] using fr.shift.shift
  let t := exponent (compactFloor (sh R)) p
  have prior : Δ ⊢[PRAAx] le p t := le_add_right _ _
  have near := distance_at_earlier_precisions p q t q prior (le_refl q)
    (point_at (nameF f) (data (sh R) (sh x)) t q (name_regular f (sh R) (sh x) fs))
  simpa only [Δ, sh, p, q, Syn.shift, subst_delayedData, GaussianRadiusExponentialName.subst_data] using
    distance_congr (delayed_exponential_at f (sh R) (sh x) p rs).eqSymm (.eqRefl _) (.eqRefl _) (.eqRefl _) near

end LeanProofs.IPRA.Analysis.GaussianDelayedExponentialLogSource
