import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderGermDerivative
import IPRADerivations.Analysis.RationalArithmetic.Directions.GaussianRationalTravelScaling
import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteFactorialDenominator

/-! Read the canceled prime-window quotient on a normalized chart with
physical displacement t = u/B. -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPhysicalGermScale

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianEuclideanResidualRadius (coefficientBounds coefficient_at subst_coefficientBounds)
open GaussianRationalHorner (evaluate canonical qzero qadd qmul horner_canonical qmul_canonical positive_product)
open GaussianRationalMetric (bounded qsub subst_bounded)
open GaussianRationalReciprocal (qone reciprocal bound_congr bounded_product_one qone_bounded)
open GaussianRationalPowerDifference (bounded_sum_one)
open GaussianRationalPolynomialBuffers (leftPad pad_evaluation pad_length pad_leading pad_tail
  appendZero append_evaluation append_length append_lookup added added_evaluation added_length added_lookup)
open GaussianRationalCoefficientScaling (scaled scaled_lookup scaled_length evaluation_linearity)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr qsub_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalLowerBounds (lower lower_congr product_lower reciprocal_identity_of_lower)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open GaussianRationalNaturalScale (natScale natScale_as_product)
open GaussianNamedNaturalScale (natural_point_bound)
open GaussianMonicResidualRadius (zero_bounded)
open GaussianRationalQuotientPerturbation (quotient)
open PrimeRemainderShiftedQuotientJet (derivative derivativeCap shiftDenominator)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearFactor (C d α : PTm n) : PTm n :=
  added (leftPad C one) (scaled (appendZero C) α) (succ (succ d))

ipra_subst linearFactor [GaussianRationalCoefficientScaling.subst_scaled,GaussianRationalPolynomialBuffers.subst_leftPad,
  GaussianRationalPolynomialBuffers.subst_appendZero,GaussianRationalPolynomialBuffers.subst_added]

theorem linear_factor_length (C d α : PTm n) :
    Γ ⊢[PRAAx] length (linearFactor C d α) ≐ succ (succ d) := added_length _ _ _

theorem linear_factor_value (C d α u : PTm n) (h : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (linearFactor C d α) u ≐ qmul (qadd qone (qmul α u)) (evaluate C u) := by
  let A := leftPad C one
  let D := appendZero C
  let E := scaled D α
  let v := evaluate C u
  have hl : Γ ⊢[PRAAx] length A ≐ succ (succ d) :=
    (pad_length C one).eqTrans ((congrAdd (.eqRefl _) h).eqTrans (by ipra_ring))
  have hr : Γ ⊢[PRAAx] length E ≐ succ (succ d) :=
    (scaled_length D α).eqTrans ((append_length C).eqTrans (congrSucc h))
  have rd : Γ ⊢[PRAAx] evaluate E u ≐ qmul (qmul α u) v :=
    (evaluation_linearity D α u).eqTrans ((qmul_congr (.eqRefl _) (append_evaluation C u)).eqTrans
      ((qmul_congr (.eqRefl _) (qmul_commutative v u)).eqTrans (GaussianReciprocalHorner.qmul_associative α u v).eqSymm))
  have sum := (added_evaluation A E _ u hl hr).eqTrans (qadd_congr (pad_evaluation C one u) rd)
  have factor : Γ ⊢[PRAAx] qmul (qadd qone (qmul α u)) v ≐ qadd v (qmul (qmul α u) v) :=
    (GaussianRationalPolynomialBuffers.distribute_right qone (qmul α u) v).eqTrans
      (qadd_congr ((qmul_commutative qone v).eqTrans (GaussianReciprocalHorner.qmul_one_right v (horner_canonical _ _ _)))
        (.eqRefl _))
  exact sum.eqTrans factor.eqSymm

theorem linear_factor_center (C d α : PTm n) (h : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (linearFactor C d α) qzero ≐ evaluate C qzero := by
  have unit : Γ ⊢[PRAAx] qadd qone (qmul α qzero) ≐ qone :=
    (qadd_congr (.eqRefl _) (GaussianRationalSyntheticDivision.qmul_zero_right α)).eqTrans
      (GaussianRationalLinearProduct.qadd_zero_right qone GaussianRationalSyntheticDivision.qone_canonical)
  let v := evaluate C qzero
  exact (linear_factor_value C d α qzero h).eqTrans ((qmul_congr unit (.eqRefl v)).eqTrans
    ((qmul_commutative qone v).eqTrans (GaussianReciprocalHorner.qmul_one_right v (horner_canonical _ _ _))))

private theorem pad_row_bound (C M i : PTm n) (h : Γ ⊢[PRAAx] coefficientBounds C M)
    (hi : Γ ⊢[PRAAx] lt i (succ (length C))) : Γ ⊢[PRAAx] bounded (entry (leftPad C one) i) M one := by
  refine .orE (lt_or_le i one) ?_ ?_
  · exact bound_congr (pad_leading C one i Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _) (zero_bounded _ _ (le_refl _))
  · let Δ := le one i :: Γ
    have form : Δ ⊢[PRAAx] i ≐ succ (pred i) := Common.pos_of_one_le Prf.hyp0
    have predLive : Δ ⊢[PRAAx] lt (pred i) (length C) :=
      Order.le_of_lt_succ (lt_congr form (.eqRefl _) hi.wk)
    have read : Δ ⊢[PRAAx] entry (leftPad C one) i ≐ entry C (pred i) :=
      (LeanProofs.IPRA.Foundations.SequenceComposition.entry_congr (.eqRefl _) (form.eqTrans (by ipra_ring))).eqTrans
        (pad_tail C one (pred i) predLive)
    exact bound_congr read.eqSymm (.eqRefl _) (.eqRefl _) (coefficient_at C M (pred i) h.wk predLive)

private theorem append_row_bound (C M i : PTm n) (h : Γ ⊢[PRAAx] coefficientBounds C M)
    (hi : Γ ⊢[PRAAx] lt i (succ (length C))) : Γ ⊢[PRAAx] bounded (entry (appendZero C) i) M one := by
  have e := append_lookup C i (Order.le_of_lt_succ hi)
  refine .orE (lt_or_le i (length C)) ?_ ?_
  · exact bound_congr (e.wk.eqTrans (GaussianRationalLinearProduct.padded_inside _ _ _ Prf.hyp0)).eqSymm
      (.eqRefl _) (.eqRefl _) (coefficient_at _ _ _ h.wk Prf.hyp0)
  · exact bound_congr (e.wk.eqTrans (GaussianRationalLinearProduct.padded_outside _ _ _ Prf.hyp0)).eqSymm
      (.eqRefl _) (.eqRefl _) (zero_bounded _ _ (le_refl _))

/-- Multiplication by 1+αu at unit slope cap doubles the coefficient
budget, uniformly in the buffer length. -/
theorem linear_factor_coefficients (C d α M : PTm n)
    (hL : Γ ⊢[PRAAx] length C ≐ succ d) (hC : Γ ⊢[PRAAx] coefficientBounds C M)
    (hα : Γ ⊢[PRAAx] bounded α one one) :
    Γ ⊢[PRAAx] coefficientBounds (linearFactor C d α) (M+M) := by
  refine .allI (.impI ?_)
  let sh (u : PTm n) := Syn.shift u
  let i : PTm (n+1) := var 0
  let L := linearFactor (sh C) (sh d) (sh α)
  let Δ := lt i (length L) :: Γ.map Fm.shift
  have hs : Δ ⊢[PRAAx] length (sh C) ≐ succ (sh d) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using hL.shift.wk
  have cs : Δ ⊢[PRAAx] coefficientBounds (sh C) (sh M) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientBounds] using hC.shift.wk
  have as : Δ ⊢[PRAAx] bounded (sh α) one one := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_bounded,PTm.subst_succ,PTm.subst_zero] using hα.shift.wk
  have live : Δ ⊢[PRAAx] lt i (succ (succ (sh d))) :=
    lt_congr (.eqRefl _) (linear_factor_length _ _ _) Prf.hyp0
  have localIdx : Δ ⊢[PRAAx] lt i (succ (length (sh C))) :=
    lt_congr (.eqRefl _) (congrSucc hs).eqSymm live
  let A := leftPad (sh C) one
  let E := appendZero (sh C)
  let D := scaled E (sh α)
  have lh := pad_row_bound (sh C) (sh M) i cs localIdx
  have rh := append_row_bound (sh C) (sh M) i cs localIdx
  have elive : Δ ⊢[PRAAx] lt i (length E) := lt_congr (.eqRefl _) (append_length _).eqSymm localIdx
  have rs := bound_congr (scaled_lookup E (sh α) i elive).eqSymm (one_mul _) (.eqRefl _) (bounded_product_one as rh)
  have bound : Δ ⊢[PRAAx] bounded (entry L i) (sh M+sh M) one :=
    bound_congr (added_lookup A D _ i live).eqSymm (.eqRefl _) (.eqRefl _) (bounded_sum_one lh rs)
  simpa only [Δ,i,L,sh,Syn.shift,subst_linearFactor,PTm.subst_add] using bound

def numeratorInput (P dP : PTm n) : PTm n := linearFactor P dP qone
def denominatorInput (Q dQ B : PTm n) : PTm n := linearFactor Q dQ (radiusPoint one B)

def normalizedMesh (B a : PTm n) : PTm n := radiusPoint B (pw a (num 3))

def meshThreshold (M D B : PTm n) : PTm n :=
  B*shiftDenominator (PrimeRemainderGermDerivative.coefficientCap (M+M)) (D*D)

/-- The finite normalized jet scaled to physical derivative units.
The extra factor B converts the divided difference, while B^e
converts the derivative of order e. -/
def scaledJetAt (P Q dP dQ B u K e : PTm n) : PTm n :=
  let P' := numeratorInput P dP
  let Q' := denominatorInput Q dQ B
  let p := PrimeRemainderGermPolynomial.numerator P' Q' (succ dP) (succ dQ)
  let q := PrimeRemainderGermPolynomial.denominator Q' (succ dQ)
  natScale (pw B (succ e)) (derivative p q (succ dP+succ dQ) (succ (succ dQ)) u K e)

def scaledJet (P Q dP dQ B a K e : PTm n) : PTm n :=
  scaledJetAt P Q dP dQ B (normalizedMesh B a) K e

def scaledCap (M D B K e : PTm n) : PTm n :=
  pw B (succ e)*derivativeCap (PrimeRemainderGermDerivative.coefficientCap (M+M)) (D*D) K e

theorem scaled_jet_bound_at (P Q dP dQ B u M D K e : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hB : Γ ⊢[PRAAx] le one B) (uc : Γ ⊢[PRAAx] canonical u)
    (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (ub : Γ ⊢[PRAAx] bounded u one (shiftDenominator (PrimeRemainderGermDerivative.coefficientCap (M+M)) (D*D)))
    (he : Γ ⊢[PRAAx] le e K) :
    Γ ⊢[PRAAx] bounded (scaledJetAt P Q dP dQ B u K e) (scaledCap M D B K e) one := by
  let X := numeratorInput P dP
  let Y := denominatorInput Q dQ B
  let p := PrimeRemainderGermPolynomial.numerator X Y (succ dP) (succ dQ)
  let q := PrimeRemainderGermPolynomial.denominator Y (succ dQ)
  let A := PrimeRemainderGermDerivative.coefficientCap (M+M)
  have hD2 := positive_product D D hD hD
  have lx : Γ ⊢[PRAAx] length X ≐ succ (succ dP) := linear_factor_length _ _ _
  have ly : Γ ⊢[PRAAx] length Y ≐ succ (succ dQ) := linear_factor_length _ _ _
  have hx : Γ ⊢[PRAAx] coefficientBounds X (M+M) := linear_factor_coefficients P dP qone M lp hp qone_bounded
  have alpha := GaussianCoefficientNameBounds.bounded_radius_mono_den (le_refl one) hB (radius_bounded one B hB)
  have hy : Γ ⊢[PRAAx] coefficientBounds Y (M+M) := linear_factor_coefficients Q dQ _ M lq hq alpha
  have y0 : Γ ⊢[PRAAx] lower (evaluate Y qzero) one D :=
    lower_congr (linear_factor_center Q dQ (radiusPoint one B) lq).eqSymm (.eqRefl _) (.eqRefl _) h₀
  have np : Γ ⊢[PRAAx] coefficientBounds p A := PrimeRemainderGermDerivative.numerator_coefficients X Y _ _ _ lx ly hx hy
  have nq : Γ ⊢[PRAAx] coefficientBounds q A := PrimeRemainderGermDerivative.denominator_coefficients Y _ _ ly hy
  have qc : Γ ⊢[PRAAx] lower (evaluate q qzero) one (D*D) :=
    PrimeRemainderGermPolynomial.denominator_floor_at_zero Y (succ dQ) D ly hD y0
  have jet := PrimeRemainderShiftedQuotientJet.computed_shifted_derivative_bound p q (succ dP+succ dQ) (succ (succ dQ))
    u A (D*D) K e (PrimeRemainderGermPolynomial.numerator_length X Y _ _)
    (PrimeRemainderGermPolynomial.denominator_length Y _) np nq hD2 qc uc ub he
  exact bound_congr (natScale_as_product _ _).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_product_one (natural_point_bound _) jet)


private theorem inverse_radius_positive (M D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le one (shiftDenominator (PrimeRemainderGermDerivative.coefficientCap (M+M)) (D*D)) :=
  positive_product _ _ (positive_product _ _ (Common.one_le_succ (num 7)) (positive_product D D hD hD))
    (Common.one_le_succ _)

theorem scaled_jet_bound (P Q dP dQ B a M D K e : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a)
    (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (ht : Γ ⊢[PRAAx] le (meshThreshold M D B) (pw a (num 3))) (he : Γ ⊢[PRAAx] le e K) :
    Γ ⊢[PRAAx] bounded (scaledJet P Q dP dQ B a K e) (scaledCap M D B K e) one := by
  let u := normalizedMesh B a
  let H := shiftDenominator (PrimeRemainderGermDerivative.coefficientCap (M+M)) (D*D)
  let L := pw a (num 3)
  have hL := pw_one_le ha (num 3)
  have ub : Γ ⊢[PRAAx] bounded u one H := GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hL
    (inverse_radius_positive M D hD) (le_congr (.eqRefl (B*H)) (one_mul L).eqSymm ht) (radius_bounded B L hL)
  have uc : Γ ⊢[PRAAx] canonical u := GaussianRationalHorner.ofGaussian_canonical _ _ hL
  exact scaled_jet_bound_at P Q dP dQ B u M D K e lp lq hp hq hB uc hD h₀ ub he

/-- Local coordinate used by the g-th physical cubic-mesh sample. -/
def normalizedSample (B a g : PTm n) : PTm n := radiusPoint (g*B) (pw a (num 3))

theorem sample_physical_offset (B a g : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] qmul (radiusPoint one B) (normalizedSample B a g) ≐ radiusPoint g (pw a (num 3)) := by
  let L := pw a (num 3)
  have hL := pw_one_le ha (num 3)
  exact (GaussianDominantPairAlgebra.radius_multiply one B (g*B) L hB hL).eqTrans
    ((GaussianDominantPairAlgebra.radius_congr (one_mul (g*B)) (mul_comm B L)).eqTrans
      (GaussianEulerIncompleteFactorialDenominator.radius_rescale g L B hL hB))

/-- The physical derivative-scale bound applies at every numerator of
the cubic mesh, with its explicit smallness condition. -/
theorem scaled_jet_sample_bound (P Q dP dQ B a g M D K e : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a)
    (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (ht : Γ ⊢[PRAAx] le (g*meshThreshold M D B) (pw a (num 3))) (he : Γ ⊢[PRAAx] le e K) :
    Γ ⊢[PRAAx] bounded (scaledJetAt P Q dP dQ B (normalizedSample B a g) K e) (scaledCap M D B K e) one := by
  let u := normalizedSample B a g
  let H := shiftDenominator (PrimeRemainderGermDerivative.coefficientCap (M+M)) (D*D)
  let L := pw a (num 3)
  have hL := pw_one_le ha (num 3)
  have spend : Γ ⊢[PRAAx] le ((g*B)*H) (one*L) :=
    le_congr (mul_assoc g B H).eqSymm (one_mul L).eqSymm ht
  have ub : Γ ⊢[PRAAx] bounded u one H := GaussianCoefficientNameBounds.bounded_radius_mono _ _ _ _ _ hL
    (inverse_radius_positive M D hD) spend (radius_bounded (g*B) L hL)
  have uc : Γ ⊢[PRAAx] canonical u := GaussianRationalHorner.ofGaussian_canonical _ _ hL
  exact scaled_jet_bound_at P Q dP dQ B u M D K e lp lq hp hq hB uc hD h₀ ub he

private theorem quotient_congr {p p' q q' : PTm n}
    (hp : Γ ⊢[PRAAx] p ≐ p') (hq : Γ ⊢[PRAAx] q ≐ q') :
    Γ ⊢[PRAAx] quotient p q ≐ quotient p' q' := by
  have e : Γ ⊢[PRAAx] reciprocal q ≐ reciprocal q' := by
    ipra_congr (reciprocal (var 0) : PTm 1) with [hq] using [GaussianRationalReciprocal.subst_reciprocal]
  exact qmul_congr hp e

private theorem quotient_cancel_factor (f p q U V : PTm n)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V)
    (hf : Γ ⊢[PRAAx] lower f one U) (hq : Γ ⊢[PRAAx] lower q one V) :
    Γ ⊢[PRAAx] quotient (qmul f p) (qmul f q) ≐ quotient p q := by
  let c := qmul f q
  let s := quotient p q
  let r := reciprocal c
  have hUV := positive_product U V hU hV
  have lowerC : Γ ⊢[PRAAx] lower c one (U*V) :=
    lower_congr (.eqRefl _) (one_mul one) (.eqRefl _) (product_lower f q one U one V hU hV hf hq)
  have iq := reciprocal_identity_of_lower q one V (le_refl one) hV hq
  have ic := reciprocal_identity_of_lower c one (U*V) (le_refl one) hUV lowerC
  have e : Γ ⊢[PRAAx] qmul c s ≐ qmul f p :=
    (GaussianRationalPowerAlgebra.qmul_shuffle f q p (reciprocal q)).eqTrans
      ((qmul_congr (.eqRefl _) iq).eqTrans (GaussianReciprocalHorner.qmul_one_right _ (qmul_canonical f p)))
  have cs : Γ ⊢[PRAAx] canonical s := qmul_canonical p (reciprocal q)
  exact (qmul_congr e.eqSymm (.eqRefl r)).eqTrans
    ((qmul_congr (qmul_commutative c s) (.eqRefl r)).eqTrans
      ((GaussianReciprocalHorner.qmul_associative s c r).eqTrans
        ((qmul_congr (.eqRefl _) ic).eqTrans (GaussianReciprocalHorner.qmul_one_right s cs))))

private theorem original_increment (C d u : PTm n)
    (hl : Γ ⊢[PRAAx] length C ≐ succ d) (hu : Γ ⊢[PRAAx] canonical u) :
    Γ ⊢[PRAAx] evaluate C u ≐ qadd (evaluate C qzero)
      (qmul u (evaluate (GaussianRationalSyntheticDivision.quotient C qzero d) u)) :=
  (GaussianRationalSyntheticDivision.division_evaluation C qzero u d hl).eqTrans
    ((qadd_congr (qmul_congr (GaussianRationalReconstruction.qsub_zero_right u hu) (.eqRefl _)) (.eqRefl _)).eqTrans
      (GaussianRationalLinearProduct.qadd_commutative _ _))

def scaledValue (P Q dP dQ B u : PTm n) : PTm n :=
  let X := numeratorInput P dP
  let Y := denominatorInput Q dQ B
  let p := PrimeRemainderGermPolynomial.numerator X Y (succ dP) (succ dQ)
  let q := PrimeRemainderGermPolynomial.denominator Y (succ dQ)
  qmul (radiusPoint B one) (quotient (evaluate p u) (evaluate q u))

/-- Multiplying the scaled canceled value by the physical displacement u/B
recovers the original centered quotient difference, including the exact
physical s-factor 1+u/B. -/
theorem scaled_value_factor (P Q dP dQ B u U V D : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hB : Γ ⊢[PRAAx] le one B) (hu : Γ ⊢[PRAAx] canonical u)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (hunit : Γ ⊢[PRAAx] lower (qadd qone u) one U)
    (hq : Γ ⊢[PRAAx] lower
      (PrimeRemainderCenteredQuotient.shiftedDenominator (qmul (radiusPoint one B) u) (evaluate Q u)) one V)
    (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D) :
    let t := qmul (radiusPoint one B) u
    Γ ⊢[PRAAx] qmul t (scaledValue P Q dP dQ B u) ≐
      qsub (quotient (evaluate P u) (PrimeRemainderCenteredQuotient.shiftedDenominator t (evaluate Q u)))
        (quotient (evaluate P qzero) (evaluate Q qzero)) := by
  intro t
  let v := qadd qone u
  let X := numeratorInput P dP
  let Y := denominatorInput Q dQ B
  let x := evaluate X u
  let y := evaluate Y u
  let x₀ := evaluate X qzero
  let y₀ := evaluate Y qzero
  let px := evaluate (GaussianRationalSyntheticDivision.quotient X qzero (succ dP)) u
  let qy := evaluate (GaussianRationalSyntheticDivision.quotient Y qzero (succ dQ)) u
  let p := PrimeRemainderGermPolynomial.numerator X Y (succ dP) (succ dQ)
  let q := PrimeRemainderGermPolynomial.denominator Y (succ dQ)
  let G := quotient (evaluate p u) (evaluate q u)
  let Z := PrimeRemainderCenteredQuotient.shiftedDenominator t (evaluate Q u)
  let T := PrimeRemainderCenteredQuotient.shiftedDenominator u y
  have lx : Γ ⊢[PRAAx] length X ≐ succ (succ dP) := linear_factor_length _ _ _
  have ly : Γ ⊢[PRAAx] length Y ≐ succ (succ dQ) := linear_factor_length _ _ _
  have oneU : Γ ⊢[PRAAx] qmul qone u ≐ u :=
    (qmul_commutative qone u).eqTrans (GaussianReciprocalHorner.qmul_one_right u hu)
  have xAt : Γ ⊢[PRAAx] x ≐ qmul v (evaluate P u) :=
    (linear_factor_value P dP qone u lp).eqTrans (qmul_congr (qadd_congr (.eqRefl _) oneU) (.eqRefl _))
  have yAt : Γ ⊢[PRAAx] y ≐ Z := linear_factor_value Q dQ (radiusPoint one B) u lq
  have normDen : Γ ⊢[PRAAx] T ≐ qmul v Z := qmul_congr (.eqRefl v) yAt
  have hUV := positive_product U V hU hV
  have margin : Γ ⊢[PRAAx] lower T one (U*V) :=
    lower_congr normDen.eqSymm (one_mul one) (.eqRefl _) (product_lower v Z one U one V hU hV hunit hq)
  have x0At : Γ ⊢[PRAAx] x₀ ≐ evaluate P qzero := linear_factor_center P dP qone lp
  have y0At : Γ ⊢[PRAAx] y₀ ≐ evaluate Q qzero := linear_factor_center Q dQ (radiusPoint one B) lq
  have margin₀ : Γ ⊢[PRAAx] lower y₀ one D := lower_congr y0At.eqSymm (.eqRefl _) (.eqRefl _) h₀
  have read : Γ ⊢[PRAAx] G ≐ PrimeRemainderCenteredQuotient.germ u x₀ px y y₀ qy :=
    PrimeRemainderGermPolynomial.quotient_at X Y (succ dP) (succ dQ) u (U*V) D ly hUV hD margin margin₀
  have factor := PrimeRemainderCenteredQuotient.germ_factor u x x₀ px y y₀ qy (U*V) D (horner_canonical _ _ _)
    (original_increment X (succ dP) u lx hu) (original_increment Y (succ dQ) u ly hu) hUV hD margin margin₀
  have nowAt : Γ ⊢[PRAAx] quotient x T ≐ quotient (evaluate P u) Z :=
    (quotient_congr xAt normDen).eqTrans (quotient_cancel_factor v (evaluate P u) Z U V hU hV hunit hq)
  have normalized : Γ ⊢[PRAAx] qmul u G ≐
      qsub (quotient (evaluate P u) Z) (quotient (evaluate P qzero) (evaluate Q qzero)) :=
    (qmul_congr (.eqRefl u) read).eqTrans (factor.eqTrans (qsub_congr nowAt (quotient_congr x0At y0At)))
  have scale := GaussianRationalTravelScaling.inverse_radius B one hB (le_refl one)
  have unscale : Γ ⊢[PRAAx] qmul t (scaledValue P Q dP dQ B u) ≐ qmul u G :=
    (GaussianRationalPowerAlgebra.qmul_shuffle (radiusPoint one B) u (radiusPoint B one) G).eqTrans
      ((qmul_congr scale (.eqRefl _)).eqTrans ((qmul_commutative qone _).eqTrans
        (GaussianReciprocalHorner.qmul_one_right _ (qmul_canonical u G))))
  exact unscale.eqTrans normalized


/-- The physical cubic mesh has the exact shift used by the compensated
quotient, so the scale cancellation also applies to its actual queries. -/
theorem scaled_value_sample_factor (P Q dP dQ B a g U V D : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (hunit : Γ ⊢[PRAAx] lower (qadd qone (normalizedSample B a g)) one U)
    (hq : Γ ⊢[PRAAx] lower
      (PrimeRemainderCenteredQuotient.shiftedDenominator (radiusPoint g (pw a (num 3)))
        (evaluate Q (normalizedSample B a g))) one V)
    (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D) :
    let u := normalizedSample B a g
    let t := radiusPoint g (pw a (num 3))
    Γ ⊢[PRAAx] qmul t (scaledValue P Q dP dQ B u) ≐
      qsub (quotient (evaluate P u) (PrimeRemainderCenteredQuotient.shiftedDenominator t (evaluate Q u)))
        (quotient (evaluate P qzero) (evaluate Q qzero)) := by
  intro u t
  let L := pw a (num 3)
  let t' := qmul (radiusPoint one B) u
  have hL := pw_one_le ha (num 3)
  have hu : Γ ⊢[PRAAx] canonical u := GaussianRationalHorner.ofGaussian_canonical _ _ hL
  have sample : Γ ⊢[PRAAx] t' ≐ t := sample_physical_offset B a g hB ha
  let den : PTm n → PTm n → PTm n := PrimeRemainderCenteredQuotient.shiftedDenominator
  have denEq : Γ ⊢[PRAAx] den t' (evaluate Q u) ≐ den t (evaluate Q u) :=
    qmul_congr (qadd_congr (.eqRefl qone) sample) (.eqRefl _)
  have margin : Γ ⊢[PRAAx] lower (den t' (evaluate Q u)) one V :=
    lower_congr denEq.eqSymm (.eqRefl _) (.eqRefl _) hq
  have step := scaled_value_factor P Q dP dQ B u U V D lp lq hB hu hU hV hD hunit margin h₀
  exact (qmul_congr sample.eqSymm (.eqRefl _)).eqTrans
    (step.eqTrans (qsub_congr (quotient_congr (.eqRefl _) denEq) (.eqRefl _)))

open GaussianRationalLowCoefficientConvolution (exponentCoefficient exponent_inside subst_exponentCoefficient)
open GaussianRationalCoefficientRecursion (priorSum priorBody subst_priorSum)
open GaussianRationalTranslation (translated ascending_constant)
open PrimeRemainderQuotientJetBound (quotientRecursion)
open PrimeRemainderShiftedQuotientJet (shiftedTable)
open LeanProofs.IPRA.Analysis.Products (fact)

private theorem constant_at_query (C d u : PTm n) :
    Γ ⊢[PRAAx] exponentCoefficient (translated C d u) d zero ≐ evaluate C u :=
  (exponent_inside _ _ _ (zero_le d)).eqTrans (ascending_constant C d u)

private theorem jet_zero_value (P Q dP dQ u K : PTm n) :
    Γ ⊢[PRAAx] derivative P Q dP dQ u K zero ≐ quotient (evaluate P u) (evaluate Q u) := by
  let P' := translated P dP u
  let Q' := translated Q dQ u
  let H := shiftedTable P Q dP dQ u K
  let V := reciprocal (exponentCoefficient Q' dQ zero)
  let d := pred (succ K)
  let S := exponentCoefficient H d zero
  have recurrence : Γ ⊢[PRAAx] quotientRecursion P' Q' H dP dQ d V K :=
    PrimeRemainderComputedJet.computed_recursion P' Q' dP dQ V K
  have rule : Γ ⊢[PRAAx] lt zero (succ K) ⟶ S ≐
      qmul V (qsub (exponentCoefficient P' dP zero) (priorSum Q' dQ H d zero)) := by
    simpa only [quotientRecursion,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_exponentCoefficient,subst_priorSum,
      GaussianRationalHorner.subst_qmul,GaussianRationalMetric.subst_qsub,PTm.subst_succ,
      Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using recurrence.allE zero
  have rp : Γ ⊢[PRAAx] reciprocal (exponentCoefficient Q' dQ zero) ≐ reciprocal (evaluate Q u) := by
    ipra_congr (reciprocal (var 0) : PTm 1) with [constant_at_query Q dQ u]
      using [GaussianRationalReciprocal.subst_reciprocal]
  have prior : Γ ⊢[PRAAx] priorSum Q' dQ H d zero ≐ qzero := GaussianRationalFiniteSum.sum_zero _ _
  have num : Γ ⊢[PRAAx] qsub (exponentCoefficient P' dP zero) (priorSum Q' dQ H d zero) ≐ evaluate P u :=
    (qsub_congr (constant_at_query P dP u) prior).eqTrans
      (GaussianRationalReconstruction.qsub_zero_right _ (horner_canonical _ _ _))
  have value : Γ ⊢[PRAAx] S ≐ quotient (evaluate P u) (evaluate Q u) :=
    (Prf.impE rule (Common.one_le_succ K)).eqTrans
      ((qmul_congr rp num).eqTrans (qmul_commutative _ _))
  have f0 : Γ ⊢[PRAAx] fact (zero : PTm n) ≐ one := fact_zero zero
  exact (GaussianRationalNaturalScale.natScale_congr f0 value).eqTrans
    (GaussianRationalNaturalScale.natScale_one_canonical _ (qmul_canonical _ _))

private theorem natural_point_radius (B : PTm n) :
    Γ ⊢[PRAAx] GaussianRationalNaturalScale.naturalPoint B ≐ radiusPoint B one := by
  let a := ComplexLogarithmRemainder.scale B ComplexLogarithmRemainder.oneCode
  have e : Γ ⊢[PRAAx] GaussianRootAlgebra.equal a (GaussianDominantPairAlgebra.radiusNumerator B) := by
    apply GaussianRootAlgebra.equal_of_values <;>
      simp only [a,GaussianDominantPairAlgebra.radiusNumerator,GaussianRootAlgebra.re_scale,
        GaussianRootAlgebra.im_scale,GaussianRootAlgebra.re_one,GaussianRootAlgebra.im_one,
        ComplexLogarithmRemainder.eval_re_code,ComplexLogarithmRemainder.eval_im_code,ZT.toZ_ofNat] <;> (try ipra_simps) <;> ring
  exact GaussianRationalHorner.canonical_unique _ _ _ _
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one))
    (GaussianRationalHorner.ofGaussian_canonical _ _ (le_refl one)) (le_refl one)
    (GaussianRationalNaturalScale.natural_point_represents B)
    (GaussianRationalHorner.represents_congr (.eqRefl _) (GaussianRootAlgebra.equal_symm e) (.eqRefl _)
      (GaussianDominantPairAlgebra.radius_represents B one (le_refl _)))

/-- The computed and physically scaled jet reads back the actual
canceled quotient at Taylor order zero, for every cutoff. -/
theorem scaled_jet_zero_value (P Q dP dQ B u K : PTm n) :
    Γ ⊢[PRAAx] scaledJetAt P Q dP dQ B u K zero ≐ scaledValue P Q dP dQ B u := by
  let X := numeratorInput P dP
  let Y := denominatorInput Q dQ B
  let p := PrimeRemainderGermPolynomial.numerator X Y (succ dP) (succ dQ)
  let q := PrimeRemainderGermPolynomial.denominator Y (succ dQ)
  have z := jet_zero_value (Γ := Γ) p q (succ dP+succ dQ) (succ (succ dQ)) u K
  exact (GaussianRationalNaturalScale.natScale_congr (pw_one B) z).eqTrans
    ((natScale_as_product _ _).eqTrans (qmul_congr (natural_point_radius B) (.eqRefl _)))


/-- At order zero the computed jet itself, multiplied by the actual
physical grid step, recovers the centered quotient difference. -/
theorem scaled_jet_zero_sample_factor (P Q dP dQ B a g K U V D : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a)
    (hU : Γ ⊢[PRAAx] le one U) (hV : Γ ⊢[PRAAx] le one V) (hD : Γ ⊢[PRAAx] le one D)
    (hunit : Γ ⊢[PRAAx] lower (qadd qone (normalizedSample B a g)) one U)
    (hq : Γ ⊢[PRAAx] lower
      (PrimeRemainderCenteredQuotient.shiftedDenominator (radiusPoint g (pw a (num 3)))
        (evaluate Q (normalizedSample B a g))) one V)
    (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D) :
    let u := normalizedSample B a g
    let t := radiusPoint g (pw a (num 3))
    Γ ⊢[PRAAx] qmul t (scaledJetAt P Q dP dQ B u K zero) ≐
      qsub (quotient (evaluate P u) (PrimeRemainderCenteredQuotient.shiftedDenominator t (evaluate Q u)))
        (quotient (evaluate P qzero) (evaluate Q qzero)) := by
  intro u t
  have value := scaled_jet_zero_value (Γ := Γ) P Q dP dQ B u K
  exact (qmul_congr (.eqRefl t) value).eqTrans
    (scaled_value_sample_factor P Q dP dQ B a g U V D lp lq hB ha hU hV hD hunit hq h₀)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPhysicalGermScale
