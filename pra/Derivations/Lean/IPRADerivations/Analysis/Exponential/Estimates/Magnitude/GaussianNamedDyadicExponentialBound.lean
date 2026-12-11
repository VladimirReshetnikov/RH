import IPRADerivations.Analysis.Exponential.Estimates.Magnitude.GaussianNamedNonpositiveExponentialBound
import IPRADerivations.Analysis.Exponential.PositiveAxis.NamedValues.GaussianNamedExponentialRealOrder
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.GaussianDyadicLogObservationOrder
import IPRADerivations.Analysis.RationalArithmetic.Norms.GaussianBounds.GaussianSquaredNormLower
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Foundations.PowerTactics

/-! # Exponential norm bounds from a finite dyadic logarithm comparison -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianNamedDyadicExponentialBound

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialRealPartMajorant
  (doubleScalar expF expData modulusF modulusData squared_exponential_real actual_squared_norm_sample)
open GaussianExponentialRealPart (squarePrecision)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianGammaFiniteApproximantName (exponential_input)
open GaussianPositiveRationalLogarithm (logF data sample_axis sample_canonical)
open GaussianRationalMetric (bounded qnormSq squaredTolerance)
open GaussianRationalReciprocal (bound_congr)
open GaussianRationalHorner (positive_product)
open GaussianRationalDistanceOrder (distance_symmetric norm_from_distance_same)
open GaussianNamedPositiveExponentialOrder (realOrder real_order_at)
open GaussianDyadicLogObservationOrder (clock upperReference order_to_reference order_from_reference reference_source)
open GaussianNameEquivalence (cross_symm)
open GaussianRationalLowerBounds (lower)
open GaussianSignedNameExponentialOrder (realSamples)
open RationalGaussianEmbedding (embed embed_axis embed_canonical)
open RationalValueBounds (upper upper_congr upper_two_errors_same)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private theorem real_constant (a : PTm n) : Γ ⊢[PRAAx] realSamples constantF (embed a) := by
  ipra_enter
  let A := embed (Syn.shift a)
  have read := constant_at (Γ := Γ.map Fm.shift) (var 0) A
  exact .andI (GaussianRationalHorner.canonical_congr read (embed_canonical _))
    (RationalGaussianEmbedding.axis_congr read.eqSymm (embed_axis _))

private theorem real_log (A : PTm n) : Γ ⊢[PRAAx] realSamples logF (data A one) := by
  ipra_enter
  simpa [Syn.shift, one, GaussianPositiveRationalLogarithm.sample, GaussianPositiveRationalLogarithm.subst_data] using
    Prf.andI (sample_canonical (Γ := Γ.map Fm.shift) (var 0) (Syn.shift A) one)
      (sample_axis (var 0) (Syn.shift A) one)

private theorem square_reference (q m p : PTm n) (hp : Γ ⊢[PRAAx] le (clock m) p)
    (h : Γ ⊢[PRAAx] RationalArgmin.rationalLE (doubleScalar q)
      (CountedDiskDyadicLog.scaled m (CountedDiskDyadicLog.logTwo p))) :
    Γ ⊢[PRAAx] realOrder modulusF constantF (modulusData q)
      (GaussianPositiveRationalLogarithm.fraction (upperReference m) one) := by
  let c := doubleScalar q
  let x := embed c
  let A := upperReference m
  let y := data A one
  have hc : Γ ⊢[PRAAx] RationalNormalForm.wellFormed c := RationalArithmetic.add_guard _ _
  have cmp := order_to_reference c m p hc hp h
  have hi := exponential_input (Γ := Γ) constantF x (constant_regular x)
  have hs := reference_source (Γ := Γ) m
  have order := GaussianNamedExponentialRealOrder.exponential_order constantF logF
    (GaussianNameBounds.U constantF x) (GaussianPositiveRationalLogarithm.radius A one) x y
    hi (GaussianPositiveRationalLogarithm.exponential_input _ _ hs) (real_constant c) (real_log A) cmp
  exact GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
    (squared_exponential_real q) (GaussianPositiveRationalLogarithm.exponential_fraction _ _ hs) order

private theorem integer_square_read (A K p : PTm n) (dyad : Γ ⊢[PRAAx] A ≐ unit K*unit K) :
    Γ ⊢[PRAAx] fstT (ap2 constantF p (GaussianPositiveRationalLogarithm.fraction A one)) ≐
      squaredTolerance (unit K) one := by
  refine (congrFst (constant_at p (GaussianPositiveRationalLogarithm.fraction A one))).eqTrans ?_
  have cap := GaussianRationalMetric.squared_tolerance_represents (Γ := Γ) (unit K) one (le_refl one)
  have rep := GaussianPositiveRationalLogarithm.scalar_represents (Γ := Γ) A one (le_refl one)
  have numEq : Γ ⊢[PRAAx] ZT.eq (ZT.ofNat A) (ZT.ofNat (unit K*unit K)) := by
    apply ZT.derive
    simp only [ZT.toZ_ofNat]
    exact natEq dyad
  have fractionRep := GaussianRationalHorner.scalar_congr (.eqRefl _) numEq (.eqRefl _) rep
  exact RationalFiniteSum.canonical_equal _ _ _ _ _ _ (by
    exact (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one)).andE₂.andE₁)
    (RationalNormalForm.normalize_well_formed _ _ (positive_product _ _ (le_refl one) (le_refl one)))
    fractionRep cap (le_refl one) (positive_product _ _ (le_refl one) (le_refl one))
    (by apply ZT.derive; simp [ZT.toZ_mul, ZT.toZ_ofNat])

private theorem square_radius_read (q m p K t : PTm n)
    (hi : Γ ⊢[PRAAx] succ m ≐ two*K)
    (hp : Γ ⊢[PRAAx] le (clock m) p)
    (h : Γ ⊢[PRAAx] RationalArgmin.rationalLE (doubleScalar q)
      (CountedDiskDyadicLog.scaled m (CountedDiskDyadicLog.logTwo p))) :
    Γ ⊢[PRAAx] upper (qnormSq (ap2 expF (squarePrecision expF t (expData q)) (expData q)))
      (squaredTolerance (unit K) one) two (unit t) := by
  have dyad : Γ ⊢[PRAAx] upperReference m ≐ unit K*unit K :=
    (congrAp2 powF (hi.eqTrans (by ipra_ring)) (.eqRefl two)).eqTrans (pw_add two K K)
  have read := integer_square_read (upperReference m) K t dyad
  have order := square_reference q m p hp h
  exact upper_congr (actual_squared_norm_sample q t) read (.eqRefl _) (.eqRefl _)
    (upper_two_errors_same (unit_positive t) (real_order_at _ _ _ _ t t order))

/-- If the real part of the doubled exponent has the paid dyadic logarithm
reference `2^(2K)`, the actual exponential observation is bounded by
`2^K + 6·2^-t`. The harmonic and Taylor precisions are independent. -/
theorem constant_bound (q R m p K t : PTm n)
    (hq : Γ ⊢[PRAAx] bounded q R one)
    (hi : Γ ⊢[PRAAx] succ m ≐ two*K)
    (hp : Γ ⊢[PRAAx] le (clock m) p)
    (h : Γ ⊢[PRAAx] RationalArgmin.rationalLE (doubleScalar q)
      (CountedDiskDyadicLog.scaled m (CountedDiskDyadicLog.logTwo p))) :
    Γ ⊢[PRAAx] bounded (GaussianRadiusExponentialName.sample constantF R t q)
      (unit K*unit t+num 6) (unit t) := by
  let a := GaussianNameBounds.U constantF q
  let s := t+t
  let k := squarePrecision expF s (expData q)
  let B := unit t
  let v := ap2 expF k (expData q)
  let w := ap2 expF t (expData q)
  let z := GaussianRadiusExponentialName.sample constantF R t q
  have hB := unit_positive (Γ := Γ) t
  have sq := square_radius_read q m p K s hi hp h
  have widen : Γ ⊢[PRAAx] upper (qnormSq v) (squaredTolerance (unit K) one) (two*two) (B*B) := by
    have same := upper_congr (.eqRefl _) (.eqRefl _) (.eqRefl _) (pw_add two t t) sq
    exact RationalValueBounds.upper_mono _ _ _ _ _ _ (positive_product _ _ hB hB) same (by ipra_le!)
  have late : Γ ⊢[PRAAx] bounded v (unit K*B+two) B :=
    bound_congr (.eqRefl _) (by ipra_ring) (one_mul B)
      (GaussianSquaredNormUpper.bound_of_squared_upper v (unit K) one two B (le_refl one) hB widen)
  have reg := GaussianRadiusExponentialName.name_regular (Γ := Γ) constantF a q (exponential_input constantF q (constant_regular q))
  have later : Γ ⊢[PRAAx] le t k := le_trans (le_add_right t t)
    (GaussianEulerVerticalNormTransfer.square_clock_later expF s (expData q))
  have near := distance_symmetric _ _ _ _ hB (GaussianNameEquivalence.point_at_later _ _ _ _ reg later)
  have align := GaussianExponentialRadiusIndependence.same_input_precision constantF R a q t
    (GaussianSignedNameExponentialOrder.constant_input q R hq) (exponential_input constantF q (constant_regular q))
  have bound := norm_from_distance_same hB align (norm_from_distance_same hB near late)
  exact bound_congr (.eqRefl _) (by ipra_ring) (.eqRefl _) bound

private theorem square_reference_lower (q m p : PTm n) (hp : Γ ⊢[PRAAx] le (clock m) p)
    (h : Γ ⊢[PRAAx] RationalArgmin.rationalLE
      (CountedDiskDyadicLog.scaled (succ m) (CountedDiskDyadicLog.logTwo p)) (doubleScalar q)) :
    Γ ⊢[PRAAx] realOrder constantF modulusF
      (GaussianPositiveRationalLogarithm.fraction (unit m) one) (modulusData q) := by
  let c := doubleScalar q
  let x := embed c
  let A := unit m
  let y := data A one
  have hc : Γ ⊢[PRAAx] RationalNormalForm.wellFormed c := RationalArithmetic.add_guard _ _
  have cmp := order_from_reference c m p hc hp h
  have hi := exponential_input (Γ := Γ) constantF x (constant_regular x)
  have hs : Γ ⊢[PRAAx] GaussianPositiveRationalLogarithm.source A one := .andI (unit_positive m) (le_refl one)
  have order := GaussianNamedExponentialRealOrder.exponential_order logF constantF
    (GaussianPositiveRationalLogarithm.radius A one) (GaussianNameBounds.U constantF x) y x
    (GaussianPositiveRationalLogarithm.exponential_input _ _ hs) hi (real_log A) (real_constant c) cmp
  exact GaussianNamedRealOrderTransport.transport _ _ _ _ _ _ _ _
    (cross_symm _ _ _ _ (GaussianPositiveRationalLogarithm.exponential_fraction _ _ hs))
    (cross_symm _ _ _ _ (squared_exponential_real q)) order

private theorem square_radius_lower (q m p K t : PTm n)
    (hi : Γ ⊢[PRAAx] m ≐ two*K) (hp : Γ ⊢[PRAAx] le (clock m) p)
    (h : Γ ⊢[PRAAx] RationalArgmin.rationalLE
      (CountedDiskDyadicLog.scaled (succ m) (CountedDiskDyadicLog.logTwo p)) (doubleScalar q)) :
    Γ ⊢[PRAAx] upper (squaredTolerance (unit K) one)
      (qnormSq (ap2 expF (squarePrecision expF t (expData q)) (expData q))) two (unit t) := by
  have dyad : Γ ⊢[PRAAx] unit m ≐ unit K*unit K :=
    (congrAp2 powF (hi.eqTrans (by ipra_ring)) (.eqRefl two)).eqTrans (pw_add two K K)
  have read := integer_square_read (unit m) K t dyad
  have order := square_reference_lower q m p hp h
  exact upper_congr read (actual_squared_norm_sample q t) (.eqRefl _) (.eqRefl _)
    (upper_two_errors_same (unit_positive t) (real_order_at _ _ _ _ t t order))

/-- A paid lower comparison against the doubled dyadic logarithm yields
a lower bound `2^K/4` at the original finite complex observation. -/
theorem constant_lower (q R m p K t : PTm n) (hq : Γ ⊢[PRAAx] bounded q R one)
    (hi : Γ ⊢[PRAAx] m ≐ two*K) (hp : Γ ⊢[PRAAx] le (clock m) p)
    (ht : Γ ⊢[PRAAx] le (num 5) t)
    (h : Γ ⊢[PRAAx] RationalArgmin.rationalLE
      (CountedDiskDyadicLog.scaled (succ m) (CountedDiskDyadicLog.logTwo p)) (doubleScalar q)) :
    Γ ⊢[PRAAx] lower (GaussianRadiusExponentialName.sample constantF R t q) (unit K) (num 4) := by
  let a := GaussianNameBounds.U constantF q
  let s := t+t
  let k := squarePrecision expF s (expData q)
  let B := unit t
  let v := ap2 expF k (expData q)
  let w := ap2 expF t (expData q)
  let z := GaussianRadiusExponentialName.sample constantF R t q
  have hB := unit_positive (Γ := Γ) t
  have tiny : Γ ⊢[PRAAx] le (num 32) B :=
    le_congr (by ipra_pow_eq : Γ ⊢[PRAAx] pw two (num 5) ≐ num 32) (.eqRefl _)
      (pw_le_pw_exp Common.one_le_two ht)
  have tinier : Γ ⊢[PRAAx] le (num 8) (unit s) :=
    le_trans (by ipra_le!) (le_trans tiny (pw_le_pw_exp Common.one_le_two (le_add_right t t)))
  have late := GaussianSquaredNormLower.half_of_square v (unit K) (unit s) (unit_positive K)
    tinier (square_radius_lower q m p K s hi hp h)
  have reg := GaussianRadiusExponentialName.name_regular (Γ := Γ) constantF a q (exponential_input constantF q (constant_regular q))
  have later : Γ ⊢[PRAAx] le t k := le_trans (le_add_right t t)
    (GaussianEulerVerticalNormTransfer.square_clock_later expF s (expData q))
  have vw := GaussianNameEquivalence.point_at_later _ _ _ _ reg later
  have zw := GaussianExponentialRadiusIndependence.same_input_precision constantF R a q t
    (GaussianSignedNameExponentialOrder.constant_input q R hq) (exponential_input constantF q (constant_regular q))
  have near := GaussianRationalDistanceOrder.distance_triangle_same v w z two two B hB vw
    (distance_symmetric _ _ _ _ hB zw)
  exact GaussianSquaredNormLower.quarter_from_nearby z v (unit K) B (unit_positive K) tiny
    (GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _) near) late

#print axioms constant_bound
#print axioms constant_lower

end LeanProofs.IPRA.Analysis.GaussianNamedDyadicExponentialBound
