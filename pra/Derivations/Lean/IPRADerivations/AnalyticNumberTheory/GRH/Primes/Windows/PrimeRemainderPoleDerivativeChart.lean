import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderOriginalChartNormalization
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartDerivativeTransport
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightRawDerivative
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPhysicalGermScale
import IPRADerivations.Analysis.Polynomials.Taylor.GaussianRational.GaussianRationalPolynomialEulerSlope
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.SlackRemoval.RationalClosure

/-! Build the derivative numerator of a normalized pole chart with the
same half dilation as its denominator. The Taylor factor is paid by the
dyadic row weight, independently of the polynomial degree. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPoleDerivativeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry sequence sequence_length sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (canonical evaluate horner hornerF horner_succ horner_canonical qadd qmul qmul_canonical
  qzero positive_product)
open GaussianRationalHornerDerivative (derivativePrefix)
open GaussianRationalMetric (bounded)
open GaussianEuclideanResidualRadius (coefficientBounds coefficient_at subst_coefficientBounds)
open GaussianRationalSyntheticDivision (qadd_congr qmul_congr quotient quotient_length quotient_lookup)
open GaussianRationalNaturalScale (natScale natScale_congr natScale_as_product natScale_one_canonical)
open GaussianRationalEulerCoefficients (euler euler_lookup rowBody row_at)
open GaussianRationalPolynomialDilation (dilated dilated_lookup dilated_length dilation_evaluation subst_dilated)
open GaussianRationalCoefficientScaling (scaled scaled_length scaled_lookup evaluation_linearity subst_scaled)
open GaussianRationalReciprocal (power bound_congr bounded_product bounded_power)
open GaussianCoefficientNameBounds (bounded_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open PrincipalRightRawDerivative (derivative_eq_quotient_at_base)
open PrimeRemainderPhysicalGermScale (normalizedSample)
open GaussianRationalTravelScaling (radius)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def derivativeRows (C d : PTm n) : PTm n := sequence rowBody d (pairT C d)

ipra_subst derivativeRows [LeanProofs.IPRA.Foundations.MasterCertificate.subst_sequence]

private theorem derivative_rows_length (C d : PTm n) : Γ ⊢[PRAAx] length (derivativeRows C d) ≐ d :=
  sequence_length _ _ _

private theorem derivative_row (C d i : PTm n) (hi : Γ ⊢[PRAAx] lt i d) :
    Γ ⊢[PRAAx] entry (derivativeRows C d) i ≐ natScale (monus d i) (entry C i) :=
  (sequence_decode rowBody hi).eqTrans (row_at C d i)

private theorem same_euler_prefix (C d : PTm n) :
    Γ ⊢[PRAAx] .all (lt (var 0) (Syn.shift d) ⟶
      entry (Syn.shift (derivativeRows C d)) (var 0) ≐ entry (Syn.shift (euler C d)) (var 0)) := by
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (sh d) :: Γ.map Fm.shift
  have live : Δ ⊢[PRAAx] lt i (sh d) := Prf.hyp0
  have same := (derivative_row (sh C) (sh d) i live).eqTrans (euler_lookup (sh C) (sh d) i (le_of_lt live)).eqSymm
  simpa only [Δ,sh,i,Syn.shift,subst_derivativeRows,GaussianRationalEulerCoefficients.subst_euler] using same

private theorem derivative_rows_value (C d u : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] evaluate (derivativeRows C d) u ≐ GaussianRationalHornerDerivative.evaluate C u := by
  let j := pred d
  let Q := quotient C u d
  have pos : Γ ⊢[PRAAx] d ≐ succ j := Common.pos_of_one_le hd
  have hj : Γ ⊢[PRAAx] lt j d := lt_congr (.eqRefl _) pos.eqSymm (le_refl _)
  have eL : Γ ⊢[PRAAx] evaluate (derivativeRows C d) u ≐ horner (euler C d) u d :=
    (congrAp3 hornerF (derivative_rows_length C d) (.eqRefl _) (.eqRefl _)).eqTrans
      (GaussianRationalHorner.horner_congr_entries _ _ u d d (same_euler_prefix C d) (le_refl _))
  have w : Γ ⊢[PRAAx] monus d j ≐ one := (congrMonus pos (.eqRefl j)).eqTrans (by
    exact (congrMonus (by ipra_ring : Γ ⊢[PRAAx] succ j ≐ j+one) (.eqRefl _)).eqTrans (add_monus' _ _))
  have h : Γ ⊢[PRAAx] natScale (monus d j) (horner C u (succ j)) ≐ horner C u (succ j) :=
    (natScale_congr w (.eqRefl _)).eqTrans (natScale_one_canonical _ (horner_canonical _ _ _))
  have lhs : Γ ⊢[PRAAx] horner (euler C d) u d ≐ qadd (horner C u (succ j)) (qmul (horner Q u j) u) :=
    (congrAp3 hornerF pos (.eqRefl _) (.eqRefl _)).eqTrans
      ((GaussianRationalPolynomialEulerSlope.horner_prefix C d u j (le_of_lt hj)).eqTrans (qadd_congr h (.eqRefl _)))
  have rhs : Γ ⊢[PRAAx] evaluate Q u ≐ qadd (qmul (horner Q u j) u) (horner C u (succ j)) :=
    (congrAp3 hornerF ((quotient_length C u d).eqTrans pos) (.eqRefl _) (.eqRefl _)).eqTrans
      ((horner_succ Q u j).eqTrans (qadd_congr (.eqRefl _) (quotient_lookup C u d j hj)))
  exact eL.eqTrans (lhs.eqTrans ((GaussianRationalLinearProduct.qadd_commutative _ _).eqTrans
    (rhs.eqSymm.eqTrans (derivative_eq_quotient_at_base C u d hC).eqSymm)))

def valueChart (C d : PTm n) : PTm n := dilated C d (radiusPoint one two)

def slopeChart (C d B : PTm n) : PTm n :=
  scaled (dilated (derivativeRows C d) (pred d) (radiusPoint one two)) (radiusPoint B one)

ipra_subst valueChart [GaussianDominantPairAlgebra.subst_radiusPoint]

ipra_subst slopeChart [GaussianDominantPairAlgebra.subst_radiusPoint]

theorem value_length (C d : PTm n) : Γ ⊢[PRAAx] length (valueChart C d) ≐ succ d :=
  dilated_length _ _ _

theorem slope_length (C d B : PTm n) : Γ ⊢[PRAAx] length (slopeChart C d B) ≐ succ (pred d) :=
  (scaled_length _ _).eqTrans (dilated_length _ _ _)

theorem value_evaluation (C d u : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (valueChart C d) u ≐ evaluate C (qmul (radiusPoint one two) u) :=
  dilation_evaluation _ _ _ _ hC

/-- The half-dilated numerator is exactly the derivative of the normalized
chart in physical units, including its value at the pole. -/
theorem slope_evaluation (C d B u : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] evaluate (slopeChart C d B) u ≐
      qmul (radiusPoint B one) (GaussianRationalHornerDerivative.evaluate C (qmul (radiusPoint one two) u)) := by
  let r : PTm n := radiusPoint one two
  let T := derivativeRows C d
  have len := (derivative_rows_length (Γ := Γ) C d).eqTrans (Common.pos_of_one_le hd)
  exact (evaluation_linearity (dilated T (pred d) r) (radiusPoint B one) u).eqTrans
    (qmul_congr (.eqRefl _) ((dilation_evaluation T (pred d) r u len).eqTrans
      (derivative_rows_value C d (qmul r u) hC hd)))

private theorem half_power_bound (j : PTm n) :
    Γ ⊢[PRAAx] bounded (power (radiusPoint one two) j) one (pw two j) := by
  have ht : Γ ⊢[PRAAx] le one two := Common.one_le_succ one
  exact bound_congr (.eqRefl _) (pw_base_one j) (.eqRefl _)
    (bounded_power _ one two j ht (radius_bounded one two ht))

private theorem value_row (C d M i : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (h : Γ ⊢[PRAAx] coefficientBounds C M) (hi : Γ ⊢[PRAAx] le i d) :
    Γ ⊢[PRAAx] bounded (entry (valueChart C d) i) M one := by
  let j := monus d i
  let T := pw two j
  have hT : Γ ⊢[PRAAx] le one T := pw_one_le (Common.one_le_succ one) j
  have live := lt_congr (.eqRefl i) hC.eqSymm (Common.lt_succ_of_le hi)
  have c := coefficient_at C M i h live
  have raw := bounded_product _ _ M one one T (le_refl _) hT c (half_power_bound j)
  have pay : Γ ⊢[PRAAx] le ((M*one)*one) (M*(one*T)) :=
    le_congr (by ipra_ring) (by ipra_ring) (Common.mul_le_mul (le_refl M) hT)
  exact bound_congr (dilated_lookup C d (radiusPoint one two) i hi).eqSymm (.eqRefl _) (.eqRefl _)
    (bounded_radius_mono _ _ _ _ _ (positive_product one T (le_refl _) hT) (le_refl _) pay raw)

theorem value_coefficients (C d M : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (h : Γ ⊢[PRAAx] coefficientBounds C M) :
    Γ ⊢[PRAAx] coefficientBounds (valueChart C d) M := by
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (valueChart (sh C) (sh d))) :: Γ.map Fm.shift
  have ls : Δ ⊢[PRAAx] length (sh C) ≐ succ (sh d) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using hC.shift.wk
  have cs : Δ ⊢[PRAAx] coefficientBounds (sh C) (sh M) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientBounds] using h.shift.wk
  have live : Δ ⊢[PRAAx] le i (sh d) := Order.le_of_lt_succ (lt_congr (.eqRefl _) (value_length _ _) Prf.hyp0)
  simpa only [Δ,i,sh,Syn.shift,subst_valueChart] using value_row (sh C) (sh d) (sh M) i ls cs live

private theorem slope_row (C d B M i : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (h : Γ ⊢[PRAAx] coefficientBounds C M)
    (hd : Γ ⊢[PRAAx] le one d) (hi : Γ ⊢[PRAAx] le i (pred d)) :
    Γ ⊢[PRAAx] bounded (entry (slopeChart C d B) i) (B*M) one := by
  let j := monus (pred d) i
  let T := pw two j
  let a : PTm n := radiusPoint one two
  let E := dilated (derivativeRows C d) (pred d) a
  have hT : Γ ⊢[PRAAx] le one T := pw_one_le (Common.one_le_succ one) j
  have pos : Γ ⊢[PRAAx] d ≐ succ (pred d) := Common.pos_of_one_le hd
  have live : Γ ⊢[PRAAx] lt i d := lt_congr (.eqRefl _) pos.eqSymm (Common.lt_succ_of_le hi)
  have source : Γ ⊢[PRAAx] lt i (length C) :=
    lt_congr (.eqRefl _) hC.eqSymm (lt_of_lt_of_le live (le_succ_self _))
  have cif := coefficient_at C M i h source
  have degree : Γ ⊢[PRAAx] monus d i ≐ succ j :=
    (congrMonus pos (.eqRefl _)).eqTrans (Common.monus_succ_of_le hi)
  have v : Γ ⊢[PRAAx] bounded (entry (derivativeRows C d) i) (succ j*M) one := by
    have r := (derivative_row C d i live).eqTrans
      ((natScale_congr degree (.eqRefl _)).eqTrans (natScale_as_product _ _))
    exact bound_congr r.eqSymm (.eqRefl _) (.eqRefl _)
      (GaussianRationalReciprocal.bounded_product_one (GaussianNamedNaturalScale.natural_point_bound _) cif)
  have raw := bounded_product _ _ (succ j*M) one one T (le_refl _) hT v (half_power_bound j)
  have pay : Γ ⊢[PRAAx] le (((succ j*M)*one)*one) (M*(one*T)) :=
    le_congr (by ipra_ring) (by ipra_ring) (Common.mul_le_mul (le_refl M) (RationalClosure.succ_le_two_pow j))
  have ev : Γ ⊢[PRAAx] bounded (entry E i) M one := bound_congr (dilated_lookup _ _ a i hi).eqSymm
    (.eqRefl _) (.eqRefl _) (bounded_radius_mono _ _ _ _ _ (positive_product one T (le_refl _) hT) (le_refl _) pay raw)
  have elive : Γ ⊢[PRAAx] lt i (length E) :=
    lt_congr (.eqRefl _) (dilated_length _ _ _).eqSymm (Common.lt_succ_of_le hi)
  exact bound_congr (scaled_lookup E _ i elive).eqSymm (.eqRefl _) (.eqRefl _)
    (GaussianRationalReciprocal.bounded_product_one (radius_bounded B one (le_refl _)) ev)

theorem slope_coefficients (C d B M : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (h : Γ ⊢[PRAAx] coefficientBounds C M) (hd : Γ ⊢[PRAAx] le one d) :
    Γ ⊢[PRAAx] coefficientBounds (slopeChart C d B) (B*M) := by
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (slopeChart (sh C) (sh d) (sh B))) :: Γ.map Fm.shift
  have ls : Δ ⊢[PRAAx] length (sh C) ≐ succ (sh d) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using hC.shift.wk
  have cs : Δ ⊢[PRAAx] coefficientBounds (sh C) (sh M) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientBounds] using h.shift.wk
  have ds : Δ ⊢[PRAAx] le one (sh d) := (Order.shift_one_le hd).wk
  have live : Δ ⊢[PRAAx] le i (pred (sh d)) := Order.le_of_lt_succ (lt_congr (.eqRefl _) (slope_length _ _ _) Prf.hyp0)
  simpa only [Δ,i,sh,Syn.shift,subst_slopeChart,PTm.subst_mul] using slope_row (sh C) (sh d) (sh B) (sh M) i ls cs ds live


private theorem widen_value_bound (C d B M : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d)
    (h : Γ ⊢[PRAAx] coefficientBounds C M) (hB : Γ ⊢[PRAAx] le one B) :
    Γ ⊢[PRAAx] coefficientBounds (valueChart C d) (B*M) := by
  have a := value_coefficients C d M hC h
  refine .allI (.impI ?_)
  let sh (t : PTm n) := Syn.shift t
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (sh (valueChart C d))) :: Γ.map Fm.shift
  have as : Δ ⊢[PRAAx] coefficientBounds (sh (valueChart C d)) (sh M) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientBounds] using a.shift.wk
  have hs : Δ ⊢[PRAAx] le one (sh B) := (Order.shift_one_le hB).wk
  have gain : Δ ⊢[PRAAx] le (sh M) (sh B*sh M) :=
    le_congr (one_mul _) (.eqRefl _) (Common.mul_le_mul hs (le_refl (sh M)))
  simpa only [Δ,i,sh,Syn.shift,PTm.subst_mul] using
    GaussianCoefficientNameBounds.bounded_radius_mono_one gain (coefficient_at _ _ i as Prf.hyp0)

private theorem doubled_mesh_offset (B a g : PTm n)
    (hB : Γ ⊢[PRAAx] le one B) (ha : Γ ⊢[PRAAx] le one a) :
    Γ ⊢[PRAAx] qmul (radiusPoint one B) (qmul (radiusPoint one two) (normalizedSample (two*B) a g)) ≐
      radiusPoint g (pw a (num 3)) := by
  let u := normalizedSample (two*B) a g
  have ht : Γ ⊢[PRAAx] le one two := Common.one_le_succ one
  have r : Γ ⊢[PRAAx] qmul (radiusPoint one B) (radiusPoint one two) ≐ radiusPoint one (two*B) :=
    (GaussianDominantPairAlgebra.radius_multiply one B one two hB ht).eqTrans
      (GaussianDominantPairAlgebra.radius_congr (one_mul one) (mul_comm B two))
  exact (GaussianReciprocalHorner.qmul_associative (radiusPoint one B) (radiusPoint one two) u).eqSymm.eqTrans
    ((qmul_congr r (.eqRefl u)).eqTrans (PrimeRemainderPhysicalGermScale.sample_physical_offset (two*B) a g
      (positive_product _ _ ht hB) ha))

open PrimeRemainderNormalizedChart (physicalChart physical_chart_length physical_chart_evaluation)
open PrimeRemainderOriginalChartNormalization
  (principalChart principalCap principal_length principal_coefficients principal_floor
    retainedChart retainedCap retained_length retained_coefficients)
open PrimeRemainderChartCenter (scheduled_degree_positive pole_point_eq_vertex)
open CountedDiskPrincipalPoleCollar (polePoint)
open QuarticTaylorBudgets (termCountFor)
open PrincipalTaylorSplit (source source_length)
open RetainedTaylorHornerRefinement (tableAt)
open GeneratedExponentTables (count)

private theorem sample_pair (C d z p B a g : PTm n)
    (hC : Γ ⊢[PRAAx] length C ≐ succ d) (hd : Γ ⊢[PRAAx] le one d)
    (hB : Γ ⊢[PRAAx] le one B) (hz : Γ ⊢[PRAAx] canonical z) (ha : Γ ⊢[PRAAx] le one a) :
    let T := physicalChart C d z p B
    let u := normalizedSample (two*B) a g
    let x := qadd z (radiusPoint g (pw a (num 3)))
    Γ ⊢[PRAAx] (evaluate (slopeChart T d B) u ≐ GaussianRationalHornerDerivative.evaluate C x) ⋏
      (evaluate (valueChart T d) u ≐ evaluate C x) := by
  intro T u x
  let w := qmul (radiusPoint one two) u
  have coord := doubled_mesh_offset B a g hB ha
  have arg : Γ ⊢[PRAAx] qadd z (qmul (radiusPoint one B) w) ≐ x :=
    qadd_congr (.eqRefl _) coord
  have len : Γ ⊢[PRAAx] length T ≐ succ d := physical_chart_length C d z p B
  have n := slope_evaluation T d B u len hd
  have dEq := value_evaluation T d u len
  have nd := PrimeRemainderChartDerivativeTransport.physical_chart_slope C d z p B w hC hd hB hz (qmul_canonical _ _)
  have dd := physical_chart_evaluation C d z p B w hC hB hz
  exact .andI (n.eqTrans (nd.eqTrans (congrAp3 GaussianRationalHornerDerivative.prefixF (.eqRefl (length C)) (.eqRefl C) arg)))
    (dEq.eqTrans (dd.eqTrans (GaussianRationalTranslation.evaluate_congr (.eqRefl C) arg)))

private theorem pole_canonical (J : PTm n) : Γ ⊢[PRAAx] canonical (polePoint J) := by
  have vertex : Γ ⊢[PRAAx] canonical (QuadraticRightBoxGrid.centeredVertex J one zero one zero) :=
    GaussianRationalHorner.canonical_pair _ _ (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
      (RationalNormalForm.normalize_well_formed _ _ (le_refl one))
  exact GaussianRationalHorner.canonical_congr (pole_point_eq_vertex J) vertex

private theorem value_at_pole (C d : PTm n) (hC : Γ ⊢[PRAAx] length C ≐ succ d) :
    Γ ⊢[PRAAx] evaluate (valueChart C d) qzero ≐ evaluate C qzero :=
  (value_evaluation C d qzero hC).eqTrans
    (GaussianRationalTranslation.evaluate_congr (.eqRefl C) (GaussianRationalSyntheticDivision.qmul_zero_right _))

def principalNumerator (q J k : PTm n) : PTm n :=
  slopeChart (principalChart q J k) (pred (termCountFor q J k)) (num 8)
def principalDenominator (q J k : PTm n) : PTm n :=
  valueChart (principalChart q J k) (pred (termCountFor q J k))
def principalPairCap (q J : PTm n) : PTm n := num 8*principalCap q J

theorem principal_pair_coefficients (q J k : PTm n) (hq : Γ ⊢[PRAAx] le one q) :
    Γ ⊢[PRAAx] coefficientBounds (principalNumerator q J k) (principalPairCap q J) ⋏
      coefficientBounds (principalDenominator q J k) (principalPairCap q J) :=
  .andI (slope_coefficients _ _ _ _ (principal_length q J k) (principal_coefficients q J k hq)
      (scheduled_degree_positive q J k))
    (widen_value_bound _ _ _ _ (principal_length q J k) (principal_coefficients q J k hq) (Common.one_le_succ (num 7)))

/-- The width-16 chart evaluates the actual principal numerator and
denominator at the same physical cubic-mesh point. -/
theorem principal_sample_values (q J k a g : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    let u := normalizedSample (num 16) a g
    let x := qadd (polePoint J) (radiusPoint g (pw a (num 3)))
    Γ ⊢[PRAAx] (evaluate (principalNumerator q J k) u ≐ GaussianRationalHornerDerivative.evaluate (source q J k) x) ⋏
      (evaluate (principalDenominator q J k) u ≐ evaluate (source q J k) x) := by
  intro u x
  have e : Γ ⊢[PRAAx] normalizedSample (two*num 8) a g ≐ u :=
    GaussianDominantPairAlgebra.radius_congr (congrMul (.eqRefl g) (by ipra_ring)) (.eqRefl _)
  have both := sample_pair (source q J k) (pred (termCountFor q J k)) (polePoint J)
    (PrincipalRightUniformDerivative.innerNumerator J) (num 8) a g (source_length q J k)
    (scheduled_degree_positive q J k) (Common.one_le_succ (num 7)) (pole_canonical J) ha
  exact .andI ((GaussianRationalTranslation.evaluate_congr (.eqRefl (principalNumerator q J k)) e.eqSymm).eqTrans both.andE₁)
    ((GaussianRationalTranslation.evaluate_congr (.eqRefl (principalDenominator q J k)) e.eqSymm).eqTrans both.andE₂)

theorem principal_denominator_floor (q J L : PTm n) (hq : Γ ⊢[PRAAx] le one q)
    (hL : Γ ⊢[PRAAx] le (num 8) L) :
    let k := succ (CountedDiskPrincipalSplitChart.reportSplitStage q J L)
    Γ ⊢[PRAAx] GaussianRationalLowerBounds.lower (evaluate (principalDenominator q J k) qzero) (num 3) (num 8*q) := by
  intro k
  exact GaussianRationalLowerBounds.lower_congr (value_at_pole _ _ (principal_length q J k)).eqSymm (.eqRefl _) (.eqRefl _)
    (principal_floor q J L hq hL)

def retainedNumerator (q b J k s : PTm n) : PTm n :=
  slopeChart (retainedChart q b J k s) (pred (termCountFor q J k)) (num 128)
def retainedDenominator (q b J k s : PTm n) : PTm n :=
  valueChart (retainedChart q b J k s) (pred (termCountFor q J k))
def retainedPairCap (q J : PTm n) : PTm n := num 128*retainedCap q J

theorem retained_pair_coefficients (q b J k s : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : Γ ⊢[PRAAx] le (CharacterRootPhaseCutoffs.phasePrecisionFloor
      (RetainedCharacterDyadicCycle.cyclePrecision q zero)) s) :
    Γ ⊢[PRAAx] coefficientBounds (retainedNumerator q b J k s) (retainedPairCap q J) ⋏
      coefficientBounds (retainedDenominator q b J k s) (retainedPairCap q J) := by
  have cap := retained_coefficients q b J k s hq hb hs
  have len := retained_length (Γ := Γ) q b J k s
  exact .andI (slope_coefficients _ _ _ _ len cap (scheduled_degree_positive q J k))
    (widen_value_bound _ _ _ _ len cap (Common.one_le_succ (num 127)))

/-- The width-256 chart evaluates the actual retained numerator and
denominator at the same physical cubic-mesh point. -/
theorem retained_sample_values (q b J k s a g : PTm n) (ha : Γ ⊢[PRAAx] le one a) :
    let u := normalizedSample (num 256) a g
    let x := qadd (polePoint J) (radiusPoint g (pw a (num 3)))
    Γ ⊢[PRAAx] (evaluate (retainedNumerator q b J k s) u ≐
      GaussianRationalHornerDerivative.evaluate (tableAt q b J k s) x) ⋏
      (evaluate (retainedDenominator q b J k s) u ≐ evaluate (tableAt q b J k s) x) := by
  intro u x
  have e : Γ ⊢[PRAAx] normalizedSample (two*num 128) a g ≐ u :=
    GaussianDominantPairAlgebra.radius_congr (congrMul (.eqRefl g) (by ipra_ring)) (.eqRefl _)
  have len : Γ ⊢[PRAAx] length (tableAt q b J k s) ≐ succ (pred (termCountFor q J k)) :=
    (RetainedTaylorDegreeRefinement.table_length q b J k s).eqTrans
      (Common.pos_of_one_le (QuarticTaylorBudgets.termCountFor_positive q J k))
  have both := sample_pair (tableAt q b J k s) (pred (termCountFor q J k)) (polePoint J)
    (RetainedTaylorDegreeBudget.innerNumerator J) (num 128) a g len
    (scheduled_degree_positive q J k) (Common.one_le_succ (num 127)) (pole_canonical J) ha
  exact .andI ((GaussianRationalTranslation.evaluate_congr (.eqRefl (retainedNumerator q b J k s)) e.eqSymm).eqTrans both.andE₁)
    ((GaussianRationalTranslation.evaluate_congr (.eqRefl (retainedDenominator q b J k s)) e.eqSymm).eqTrans both.andE₂)


theorem retained_denominator_center (q b J k s : PTm n) :
    Γ ⊢[PRAAx] evaluate (retainedDenominator q b J k s) qzero ≐ evaluate (tableAt q b J k s) (polePoint J) := by
  have len : Γ ⊢[PRAAx] length (tableAt q b J k s) ≐ succ (pred (termCountFor q J k)) :=
    (RetainedTaylorDegreeRefinement.table_length q b J k s).eqTrans
      (Common.pos_of_one_le (QuarticTaylorBudgets.termCountFor_positive q J k))
  exact (value_at_pole _ _ (retained_length q b J k s)).eqTrans
    (PrimeRemainderNormalizedChart.physical_chart_center _ _ _ _ _ len
      (Common.one_le_succ (num 127)) (pole_canonical J))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderPoleDerivativeChart
