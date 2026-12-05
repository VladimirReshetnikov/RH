import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderComputedJet
import IPRADerivations.Analysis.RationalArithmetic.Translations.GaussianRationalTranslation
import IPRADerivations.Analysis.RationalArithmetic.OrderBounds.GaussianRationalWeightedApartness

/-! Bounds for the computed quotient jet after translating finite Horner polynomials
to a rational center. The translated coefficient cap depends on the requested
Taylor order and the source cap, independently of the polynomial lengths. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderShiftedQuotientJet

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedSyntax (BFm formula)
open LeanProofs.IPRA.Foundations.BoundedSyntaxInduction (induction_of_formula)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length entry_congr)
open GaussianRationalHorner (horner horner_zero horner_succ evaluate qzero qadd qmul positive_product subst_horner)
open GaussianRationalMetric (bounded boundedSyntax distanceBounded subst_bounded)
open GaussianRationalReciprocal (bound_congr bounded_product bounded_sum reciprocal)
open GaussianCoefficientNameBounds (bounded_radius_mono bounded_radius_mono_den bounded_radius_mono_one)
open GaussianEuclideanResidualRadius (coefficientBounds coefficient_at subst_coefficientBounds)
open GaussianMonicResidualRadius (zero_bounded)
open GaussianRationalSyntheticDivision (quotient quotient_length quotient_lookup)
open GaussianRationalTranslation (translated translated_length translated_canonical)
open GaussianRationalTranslationStages (stage stage_zero stage_succ remaining)
open GaussianRationalLowCoefficientConvolution
  (exponentCoefficient exponent_inside exponent_outside subst_exponentCoefficient)
open GaussianRationalLowerBounds (lower)
open GaussianRationalNaturalScale (natScale)
open GaussianRationalDistanceOrder (distance_symmetric distance_radius_mono)
open GaussianDominantPairAlgebra (radiusPoint radius_bounded)
open LeanProofs.IPRA.Analysis.Products (fact)

variable {n : ℕ} {Γ : List (Fm PTm n)}

private def shiftCap (M j : PTm n) : PTm n := M*pw two j

ipra_subst shiftCap

private theorem horner_half_bound (C t M k : PTm n)
    (hC : Γ ⊢[PRAAx] coefficientBounds C M) (ht : Γ ⊢[PRAAx] bounded t one two)
    (hk : Γ ⊢[PRAAx] le k (length C)) :
    Γ ⊢[PRAAx] bounded (horner C t k) (M*two) one := by
  let sh (x : PTm n) := Syn.shift x
  have cs : Γ.map Fm.shift ⊢[PRAAx] coefficientBounds (sh C) (sh M) := by
    simpa only [sh,Fm.shift,Syn.shift,subst_coefficientBounds] using hC.shift
  have ts : Γ.map Fm.shift ⊢[PRAAx] bounded (sh t) one two := by
    simpa only [sh,Fm.shift,Syn.shift,subst_bounded,PTm.subst_succ,PTm.subst_zero] using ht.shift
  have ind : Γ ⊢[PRAAx] (bounded (horner (sh C) (sh t) (var 0)) (sh M*two) one).subst (Syn.inst k) := by
    refine qfIndAtMost hk (le_QF _ _) ?_ ?_
    · ipra_ind_simp [subst_bounded,subst_horner,sh,Syn.subst_inst_shift]
      exact bound_congr (horner_zero C t).eqSymm (.eqRefl _) (.eqRefl _) (zero_bounded _ one (le_refl _))
    · ipra_ind_simp [subst_bounded,subst_horner,sh,subst_repl_shift,
        show Syn.shift (length C) = length (Syn.shift C) by simp [Syn.shift]]
      refine .impI ?_
      let j : PTm (n+1) := var 0
      let y := horner (sh C) (sh t) j
      let c := entry (sh C) j
      let Δ := lt j (length (sh C)) :: bounded y (sh M*two) one :: Γ.map Fm.shift
      have hc : Δ ⊢[PRAAx] bounded c (sh M) one := coefficient_at _ _ _ cs.wk.wk Prf.hyp0
      have ht' : Δ ⊢[PRAAx] bounded (sh t) one two := ts.wk.wk
      have htwo : Δ ⊢[PRAAx] le one two := Common.one_le_succ one
      have mul := bound_congr (.eqRefl _) (.eqRefl _) (one_mul two)
        (bounded_product y (sh t) (sh M*two) one one two (le_refl _) htwo Prf.hyp1 ht')
      have add := bounded_sum (qmul y (sh t)) c (sh M*two*one) two (sh M) one htwo (le_refl _) mul hc
      have res : Δ ⊢[PRAAx] bounded (qadd (qmul y (sh t)) c) (sh M*two) one :=
        bounded_radius_mono _ _ _ _ _ (positive_product two one htwo (le_refl _)) (le_refl _)
          (le_congr (by ipra_ring) (.eqRefl _) (le_refl ((sh M*two)*(two*one)))) add
      exact bound_congr (horner_succ _ _ _).eqSymm (.eqRefl _) (.eqRefl _) res
  ipra_simpa_inst [subst_bounded,subst_horner,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,sh] using ind

private theorem quotient_half_bound (C t d M Q B : PTm n)
    (hl : Γ ⊢[PRAAx] length C ≐ succ d)
    (hC : Γ ⊢[PRAAx] coefficientBounds C M) (ht : Γ ⊢[PRAAx] bounded t one two)
    (hQ : Γ ⊢[PRAAx] Q ≐ quotient C t d) (hB : Γ ⊢[PRAAx] M*two ≐ B) :
    Γ ⊢[PRAAx] coefficientBounds Q B := by
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (length (sh Q)) :: Γ.map Fm.shift
  have ls : Δ ⊢[PRAAx] length (sh C) ≐ succ (sh d) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using hl.shift.wk
  have cs : Δ ⊢[PRAAx] coefficientBounds (sh C) (sh M) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientBounds] using hC.shift.wk
  have ts : Δ ⊢[PRAAx] bounded (sh t) one two := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_bounded,PTm.subst_succ,PTm.subst_zero] using ht.shift.wk
  have qs : Δ ⊢[PRAAx] sh Q ≐ quotient (sh C) (sh t) (sh d) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,GaussianRationalSyntheticDivision.subst_quotient] using hQ.shift.wk
  have bs : Δ ⊢[PRAAx] sh M*two ≐ sh B := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero] using hB.shift.wk
  have live : Δ ⊢[PRAAx] lt i (sh d) :=
    lt_congr (.eqRefl _) ((congrFst qs).eqTrans (quotient_length _ _ _)) Prf.hyp0
  have before : Δ ⊢[PRAAx] le (succ i) (length (sh C)) :=
    le_congr (.eqRefl _) ls.eqSymm (le_trans live (le_succ_self _))
  exact bound_congr ((entry_congr qs (.eqRefl _)).eqTrans (quotient_lookup _ _ _ _ live)).eqSymm
    bs (.eqRefl _) (horner_half_bound _ _ _ _ cs ts before)

private def stageBounds (C d t M j : PTm n) : Fm PTm n :=
  le j d ⟶ coefficientBounds (stage C d t j) (shiftCap M j)

ipra_subst stageBounds [subst_coefficientBounds]

private def stageSyntax (C d t M j : PTm n) : BFm n :=
  .imp (.le j d) (.all (length (stage C d t j))
    (boundedSyntax (entry (Syn.shift (stage C d t j)) (var 0)) (Syn.shift (shiftCap M j)) one))

private theorem stage_formula (C d t M j : PTm n) :
    formula (stageSyntax C d t M j) = stageBounds C d t M j := by
  simp only [stageSyntax,formula,BFm.le,stageBounds,coefficientBounds,
    GaussianMonicResidualRadius.euclideanCoefficientBounds,GaussianRationalMetric.bounded_formula,
    show Syn.shift (length (stage C d t j)) = length (Syn.shift (stage C d t j)) by simp [Syn.shift]]
  rfl

private theorem stage_cap_step (C d t M j : PTm n)
    (hLen : Γ ⊢[PRAAx] length C ≐ succ d) (ht : Γ ⊢[PRAAx] bounded t one two)
    (old : Γ ⊢[PRAAx] stageBounds C d t M j) :
    Γ ⊢[PRAAx] stageBounds C d t M (succ j) := by
  refine .impI ?_
  let Δ := le (succ j) d :: Γ
  have live : Δ ⊢[PRAAx] le j d := le_trans (le_succ_self _) Prf.hyp0
  have ls := GaussianRationalTranslationStages.stage_length C d t j hLen.wk live
  have cap : Δ ⊢[PRAAx] shiftCap M j*two ≐ shiftCap M (succ j) := by
    unfold shiftCap
    exact ((mul_assoc M (pw two j) two).eqTrans (congrMul (.eqRefl M) (pw_succ two j).eqSymm))
  exact quotient_half_bound (stage C d t j) t (remaining d j) (shiftCap M j) (stage C d t (succ j))
    (shiftCap M (succ j)) ls (.impE old.wk live) ht.wk (stage_succ _ _ _ _) cap

private theorem stage_cap (C d t M j : PTm n)
    (hLen : Γ ⊢[PRAAx] length C ≐ succ d)
    (hC : Γ ⊢[PRAAx] coefficientBounds C M) (ht : Γ ⊢[PRAAx] bounded t one two)
    (hj : Γ ⊢[PRAAx] le j d) :
    Γ ⊢[PRAAx] coefficientBounds (stage C d t j) (shiftCap M j) := by
  let sh (x : PTm n) := Syn.shift x
  have base : Γ ⊢[PRAAx] stageBounds C d t M zero := by
    refine .impI (.allI (.impI ?_))
    let i : PTm (n+1) := var 0
    have ps : Syn.shift (stage C d t zero) = stage (sh C) (sh d) (sh t) zero := by
      simp [sh,Syn.shift]
    have ms : Syn.shift (shiftCap M zero) = shiftCap (sh M) zero := by
      simp [sh,Syn.shift]
    rw [ps,ms]
    let Δ := lt i (length (stage (sh C) (sh d) (sh t) zero)) ::
      (le zero d :: Γ).map Fm.shift
    have cs : Δ ⊢[PRAAx] coefficientBounds (sh C) (sh M) := by
      simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientBounds] using hC.wk.shift.wk
    have read := stage_zero (Γ := Δ) (sh C) (sh d) (sh t)
    have cap0 : Δ ⊢[PRAAx] sh M ≐ shiftCap (sh M) zero :=
      ((congrMul (.eqRefl _) (pw_zero _)).eqTrans (Common.mul_one_right _)).eqSymm
    exact bound_congr (entry_congr read.eqSymm (.eqRefl _)) cap0 (.eqRefl _)
      (coefficient_at _ _ _ cs (lt_congr (.eqRefl _) (congrFst read) Prf.hyp0))
  have ls : Γ.map Fm.shift ⊢[PRAAx] length (sh C) ≐ succ (sh d) := by
    simpa only [sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using hLen.shift
  have ts : Γ.map Fm.shift ⊢[PRAAx] bounded (sh t) one two := by
    simpa only [sh,Fm.shift,Syn.shift,subst_bounded,PTm.subst_succ,PTm.subst_zero] using ht.shift
  let A := stageBounds (sh C) (sh d) (sh t) (sh M) (var 0)
  have all : Γ ⊢[PRAAx] .all A := by
    let S := stageSyntax (sh C) (sh d) (sh t) (sh M) (var 0)
    have f : formula S = A := stage_formula _ _ _ _ _
    rw [← f]
    refine induction_of_formula S f ?_ ?_
    · simpa only [A,sh,subst_stageBounds,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using base
    · simpa only [A,sh,subst_stageBounds,Syn.subst_var,Syn.repl_zero,subst_repl_shift] using
        stage_cap_step (Γ := A :: Γ.map Fm.shift) (sh C) (sh d) (sh t) (sh M) (var 0) ls.wk ts.wk
          (Prf.hyp0 : A :: Γ.map Fm.shift ⊢[PRAAx] A)
  have r : Γ ⊢[PRAAx] stageBounds C d t M j := by
    simpa only [A,sh,subst_stageBounds,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using all.allE j
  exact .impE r hj


def translatedCap (M K : PTm n) : PTm n := shiftCap M (succ K)

ipra_subst translatedCap

private theorem translated_coefficient_bound (C d t M K i : PTm n)
    (hLen : Γ ⊢[PRAAx] length C ≐ succ d)
    (hC : Γ ⊢[PRAAx] coefficientBounds C M) (ht : Γ ⊢[PRAAx] bounded t one two)
    (hi : Γ ⊢[PRAAx] le i K) :
    Γ ⊢[PRAAx] bounded (exponentCoefficient (translated C d t) d i) (translatedCap M K) one := by
  refine .orE (lt_or_le d i) ?_ ?_
  · exact bound_congr (exponent_outside _ _ _ Prf.hyp0).eqSymm (.eqRefl _) (.eqRefl _)
      (zero_bounded _ one (le_refl _))
  · have live : le i d :: Γ ⊢[PRAAx] le i d := Prf.hyp0
    let S := stage C d t i
    have cs := stage_cap C d t M i hLen.wk hC.wk ht.wk live
    have eval : le i d :: Γ ⊢[PRAAx] bounded (evaluate S t) (shiftCap M i*two) one :=
      horner_half_bound S t (shiftCap M i) (length S) cs ht.wk (le_refl _)
    have atI := (exponent_inside (translated C d t) d i live).eqTrans
      (GaussianRationalTranslation.ascending_coefficient C d t i live)
    have hp : le i d :: Γ ⊢[PRAAx] le (succ i) (succ K) := (succ_monus_succ i K).eqTrans hi.wk
    have grow := pw_le_pw_exp (Common.one_le_succ one) hp
    have cap : le i d :: Γ ⊢[PRAAx] le (shiftCap M i*two) (translatedCap M K) := by
      unfold translatedCap shiftCap
      exact le_congr ((congrMul (.eqRefl M) (pw_succ two i)).eqTrans (mul_assoc _ _ _).eqSymm)
        (.eqRefl _) (Common.mul_le_mul (le_refl M) grow)
    exact bound_congr atI.eqSymm (.eqRefl _) (.eqRefl _) (bounded_radius_mono_one cap eval)

/-- All the actual translated Taylor coefficients through order K have the
same degree-independent cap, even if the original degree is below K. -/
theorem translated_coefficient_bounds (C d t M K : PTm n)
    (hLen : Γ ⊢[PRAAx] length C ≐ succ d)
    (hC : Γ ⊢[PRAAx] coefficientBounds C M) (ht : Γ ⊢[PRAAx] bounded t one two) :
    Γ ⊢[PRAAx] PrimeRemainderQuotientJetBound.coefficientBounds (translated C d t) d (translatedCap M K) K := by
  refine .allI (.impI ?_)
  let sh (x : PTm n) := Syn.shift x
  let i : PTm (n+1) := var 0
  let Δ := lt i (succ (sh K)) :: Γ.map Fm.shift
  have ls : Δ ⊢[PRAAx] length (sh C) ≐ succ (sh d) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,Fm.subst_eq,subst_length,PTm.subst_succ] using hLen.shift.wk
  have cs : Δ ⊢[PRAAx] coefficientBounds (sh C) (sh M) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_coefficientBounds] using hC.shift.wk
  have ts : Δ ⊢[PRAAx] bounded (sh t) one two := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,subst_bounded,PTm.subst_succ,PTm.subst_zero] using ht.shift.wk
  have hi : Δ ⊢[PRAAx] le i (sh K) := Order.le_of_lt_succ Prf.hyp0
  simpa only [sh,Δ,i,Syn.shift,GaussianRationalTranslation.subst_translated,subst_translatedCap] using
    translated_coefficient_bound (sh C) (sh d) (sh t) (sh M) (sh K) i ls cs ts hi

/-- An inverse radius guaranteeing at least half of the lower bound at zero
for the denominator at the translated center. -/
def shiftDenominator (M D : PTm n) : PTm n := num 8*D*succ M

private theorem shift_denominator_at_least_two (M D : PTm n) (hD : Γ ⊢[PRAAx] le one D) :
    Γ ⊢[PRAAx] le two (shiftDenominator M D) := by
  have base : Γ ⊢[PRAAx] le two (num 8) := le_of_eq_add (d := num 6) (by ipra_ring)
  unfold shiftDenominator
  exact le_congr (by ipra_ring) (.eqRefl _) (Common.mul_le_mul (Common.mul_le_mul base hD) (Common.one_le_succ M))

private theorem small_is_half (t M D : PTm n) (hD : Γ ⊢[PRAAx] le one D)
    (ht : Γ ⊢[PRAAx] bounded t one (shiftDenominator M D)) :
    Γ ⊢[PRAAx] bounded t one two :=
  bounded_radius_mono_den (Common.one_le_succ one) (shift_denominator_at_least_two M D hD) ht

private theorem denominator_shift_error (Q d t M D : PTm n)
    (hLen : Γ ⊢[PRAAx] length Q ≐ succ d)
    (hQ : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hD : Γ ⊢[PRAAx] le one D)
    (hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical t)
    (ht : Γ ⊢[PRAAx] bounded t one (shiftDenominator M D)) :
    Γ ⊢[PRAAx] distanceBounded (evaluate Q qzero) (evaluate Q t) one (two*D) := by
  let S := quotient Q qzero d
  let v := evaluate S t
  let r := evaluate Q qzero
  let B := shiftDenominator M D
  have htwo : Γ ⊢[PRAAx] le one two := Common.one_le_succ one
  have hB : Γ ⊢[PRAAx] le one B := le_trans htwo (shift_denominator_at_least_two M D hD)
  have h2D := positive_product two D htwo hD
  have cs : Γ ⊢[PRAAx] coefficientBounds S (M*two) :=
    quotient_half_bound Q qzero d M S (M*two) hLen hQ (zero_bounded _ _ htwo) (.eqRefl _) (.eqRefl _)
  have vv : Γ ⊢[PRAAx] bounded v (M*two*two) one :=
    horner_half_bound S t (M*two) (length S) cs (small_is_half t M D hD ht) (le_refl _)
  have e := (GaussianRationalSyntheticDivision.division_evaluation Q qzero t d hLen).eqTrans
    (GaussianRationalSyntheticDivision.qadd_congr
      (GaussianRationalSyntheticDivision.qmul_congr (GaussianRationalReconstruction.qsub_zero_right t hc) (.eqRefl v))
      (.eqRefl r))
  have delta : Γ ⊢[PRAAx] GaussianRationalMetric.qsub (evaluate Q t) r ≐ qmul t v := by
    have can := GaussianRationalHorner.qmul_canonical (Γ := Γ) t v
    exact (GaussianRationalSyntheticDivision.qsub_congr e
      (GaussianRationalSyntheticDivision.qzero_add r (GaussianRationalHorner.horner_canonical _ _ _)).eqSymm).eqTrans
      ((GaussianNameArithmetic.sum_difference_cancel_right (qmul t v) qzero r).eqTrans
        (GaussianRationalReconstruction.qsub_zero_right _ can))
  have raw := bounded_product t v one B (M*two*two) one hB (le_refl _) ht vv
  have cross : Γ ⊢[PRAAx] le ((one*(M*two*two))*(two*D)) (one*(B*one)) := by
    have m : Γ ⊢[PRAAx] le M (succ M) := le_succ_self M
    have grow := Common.mul_le_mul (le_refl (num 8*D)) m
    exact le_congr (by ipra_ring) (by dsimp only [B,shiftDenominator]; ipra_ring) grow
  have rDistance : Γ ⊢[PRAAx] distanceBounded (evaluate Q t) r one (two*D) :=
    bound_congr delta.eqSymm (.eqRefl _) (.eqRefl _)
      (bounded_radius_mono _ _ _ _ _ (positive_product B one hB (le_refl _)) h2D cross raw)
  exact distance_symmetric _ _ _ _ h2D rDistance

/-- The actual translated denominator retains half its center margin on the
explicit small disk. -/
theorem shifted_denominator_lower (Q d t M D : PTm n)
    (hLen : Γ ⊢[PRAAx] length Q ≐ succ d)
    (hQ : Γ ⊢[PRAAx] coefficientBounds Q M) (hD : Γ ⊢[PRAAx] le one D)
    (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical t)
    (ht : Γ ⊢[PRAAx] bounded t one (shiftDenominator M D)) :
    Γ ⊢[PRAAx] lower (exponentCoefficient (translated Q d t) d zero) one (two*D) := by
  have err := denominator_shift_error Q d t M D hLen hQ hD hc ht
  have margin := GaussianRationalWeightedApartness.lower_after_relative_error (evaluate Q qzero) (evaluate Q t)
    one D one hD (le_refl _) h₀
    (GaussianRationalDistanceOrder.distance_congr (.eqRefl _) (.eqRefl _) (one_mul one).eqSymm (.eqRefl _) err)
  have value : Γ ⊢[PRAAx] exponentCoefficient (translated Q d t) d zero ≐ evaluate Q t :=
    (exponent_inside (translated Q d t) d zero (zero_le d)).eqTrans
    (GaussianRationalTranslation.ascending_constant Q d t)
  exact GaussianRationalLowerBounds.lower_congr value.eqSymm (.eqRefl _) (.eqRefl _) margin


def shiftedTable (P Q dP dQ t K : PTm n) : PTm n :=
  let P' := translated P dP t
  let Q' := translated Q dQ t
  PrimeRemainderComputedJet.table P' Q' dP dQ
    (reciprocal (exponentCoefficient Q' dQ zero)) (succ K)

def derivative (P Q dP dQ t K e : PTm n) : PTm n :=
  natScale (fact e) (exponentCoefficient (shiftedTable P Q dP dQ t K) (pred (succ K)) e)

def derivativeCap (M D K e : PTm n) : PTm n :=
  let U := (two*D)*translatedCap M K
  fact e*(U*pw (succ (K*U)) e)

/-- The factorial-scaled coefficient of the actual normalized quotient table
at t, with no dependence on the input polynomial lengths in the resulting cap. -/
theorem computed_shifted_derivative_bound (P Q dP dQ t M D K e : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical t)
    (ht : Γ ⊢[PRAAx] bounded t one (shiftDenominator M D)) (he : Γ ⊢[PRAAx] le e K) :
    Γ ⊢[PRAAx] bounded (derivative P Q dP dQ t K e) (derivativeCap M D K e) one := by
  have half := small_is_half t M D hD ht
  exact PrimeRemainderComputedJet.computed_quotient_derivative_bound (translated P dP t) (translated Q dQ t)
    dP dQ (translatedCap M K) (two*D) K e
    (translated_coefficient_bounds P dP t M K lp hp half)
    (translated_coefficient_bounds Q dQ t M K lq hq half)
    (positive_product two D (Common.one_le_succ one) hD)
    (shifted_denominator_lower Q dQ t M D lq hq hD h₀ hc ht) he

/-- The same table multiplies back to the translated numerator through K,
which identifies the normalized jet independently of the numerical bound. -/
theorem shifted_product_jet (P Q dP dQ t M D K : PTm n)
    (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical t)
    (ht : Γ ⊢[PRAAx] bounded t one (shiftDenominator M D)) (hk : Γ ⊢[PRAAx] le K dQ) :
    Γ ⊢[PRAAx] PrimeRemainderQuotientJetBound.productJet (translated P dP t) (translated Q dQ t)
      (shiftedTable P Q dP dQ t K) dP dQ (pred (succ K)) K :=
  PrimeRemainderComputedJet.computed_product_jet (translated P dP t) (translated Q dQ t) dP dQ K (two*D)
    (translated_length P dP t) (translated_canonical P dP t) hk
    (positive_product two D (Common.one_le_succ one) hD) (shifted_denominator_lower Q dQ t M D lq hq hD h₀ hc ht)

def meshPoint (a : PTm n) : PTm n := radiusPoint one (pw a (num 3))

/-- Specialization to the variable cubic mesh, with the exact positive
rational offset 1/a³. -/
theorem computed_mesh_derivative_bound (P Q dP dQ a M D K e : PTm n)
    (lp : Γ ⊢[PRAAx] length P ≐ succ dP) (lq : Γ ⊢[PRAAx] length Q ≐ succ dQ)
    (hp : Γ ⊢[PRAAx] coefficientBounds P M) (hq : Γ ⊢[PRAAx] coefficientBounds Q M)
    (hD : Γ ⊢[PRAAx] le one D) (h₀ : Γ ⊢[PRAAx] lower (evaluate Q qzero) one D)
    (ha : Γ ⊢[PRAAx] le (shiftDenominator M D) (pw a (num 3))) (he : Γ ⊢[PRAAx] le e K) :
    Γ ⊢[PRAAx] bounded (derivative P Q dP dQ (meshPoint a) K e) (derivativeCap M D K e) one := by
  let B := shiftDenominator M D
  have hB : Γ ⊢[PRAAx] le one B := le_trans (Common.one_le_succ one) (shift_denominator_at_least_two M D hD)
  have hA : Γ ⊢[PRAAx] le one (pw a (num 3)) := le_trans hB ha
  have hc : Γ ⊢[PRAAx] GaussianRationalHorner.canonical (meshPoint a) :=
    GaussianRationalHorner.ofGaussian_canonical _ _ hA
  have ht : Γ ⊢[PRAAx] bounded (meshPoint a) one B :=
    bounded_radius_mono_den hB ha (radius_bounded one _ hA)
  exact computed_shifted_derivative_bound P Q dP dQ (meshPoint a) M D K e lp lq hp hq hD h₀ hc ht he

/-- Universal iPRA derivation for the actual finite rational quotient jet
on the cubic sampling mesh. -/
theorem computed_mesh_derivative_bound_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 9
    ((length (var 0) ≐ succ (var 2)) ⋏ (length (var 1) ≐ succ (var 3)) ⋏
      coefficientBounds (var 0) (var 5) ⋏ coefficientBounds (var 1) (var 5) ⋏
      le one (var 6) ⋏ lower (evaluate (var 1) qzero) one (var 6) ⋏
      le (shiftDenominator (var 5) (var 6)) (pw (var 4) (num 3)) ⋏ le (var 8) (var 7) ⟶
      bounded (derivative (var 0) (var 1) (var 2) (var 3) (meshPoint (var 4)) (var 7) (var 8))
        (derivativeCap (var 5) (var 6) (var 7) (var 8)) one) :=
  closeUniv 9 (.impI (computed_mesh_derivative_bound _ _ _ _ _ _ _ _ _
    Prf.hyp0.andE₁ Prf.hyp0.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁
    Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₁ Prf.hyp0.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeRemainderShiftedQuotientJet
