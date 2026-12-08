import IPRADerivations.Analysis.Euler.Integration.Incomplete.IntegerValues.GaussianEulerIncompleteIntegerFormula
import IPRADerivations.Analysis.Euler.Integration.Incomplete.GaussianEulerIncompleteSum
import IPRADerivations.Analysis.Names.Differences.GaussianNamedDifference
import IPRADerivations.Analysis.RationalArithmetic.Distances.MetricTactics

/-!
# The original lower incomplete Gamma formula at positive integers

The program is the genuine normalized difference of the constant
factorial name and the original finite factorial-sum upper formula.
The actual incomplete sum and original C21 factorial identity give a
finite observation calculation. Exact rational cancellation uses the
canonical original lower observation. Only its fifteen auxiliary
dyadics disappear in the final regular-name comparison.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianEulerIncompleteIntegerLowerFormula

open_ipra
open GaussianEulerIncompleteIntegerDomain (source data original_source original_regular_names)
open GaussianEulerIncompleteName (lowerF upperF)
open GaussianGammaFactorialValues (argument radius factorialValue)
open GaussianGammaCanonicalExponent (constantF constant_at constant_regular)
open GaussianNameEquivalence (crossEquivalent cross_at)
open GaussianRationalHorner (qadd canonical)
open GaussianRationalMetric (qsub distanceBounded)
open GaussianCoefficientNameBounds (unit unit_positive)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev formulaF : PR 2 := GaussianNamedDifference.nameF constantF GaussianEulerIncompleteIntegerFormula.formulaF
def formulaData (i a b : PTm n) : PTm n := GaussianNamedDifference.data
  (factorialValue i) (GaussianEulerIncompleteIntegerFormula.formulaData i a b)

ipra_subst formulaData

theorem formula_regular (i a b : PTm n) : Γ ⊢[PRAAx]
    GaussianEuclideanDistanceName.pointCN formulaF (formulaData i a b) :=
  GaussianNamedDifference.name_regular constantF GaussianEulerIncompleteIntegerFormula.formulaF _ _
    (constant_regular _) (GaussianEulerIncompleteIntegerFormula.formula_regular i a b)

theorem original_lower_canonical (p i a b : PTm n) : Γ ⊢[PRAAx]
    canonical (ap2 lowerF p (data i a b)) := by
  apply GaussianRationalHorner.canonical_congr (GaussianEulerIncompleteName.lower_at p (argument i) (radius i) one one a b)
  exact GaussianCompactRiemannName.name_canonical _ _ _ _ _ _ _ _

theorem original_diagonal (t i a b : PTm n) (h : Γ ⊢[PRAAx] source a b) : Γ ⊢[PRAAx]
    distanceBounded (ap2 lowerF t (data i a b)) (ap2 formulaF t (formulaData i a b)) (num 15) (unit t) := by
  let L := ap2 lowerF t (data i a b)
  let U := ap2 upperF t (data i a b)
  let F := factorialValue i
  let W := ap2 GaussianEulerIncompleteIntegerFormula.formulaF t
    (GaussianEulerIncompleteIntegerFormula.formulaData i a b)
  have regs := original_regular_names i a b h
  have gammaSum := cross_at _ _ _ _ t t
    (GaussianEulerIncompleteSum.original_Gamma_is_incomplete_sum (argument i) (radius i) one one a b (original_source i a b h))
  have gammaFact := cross_at (Γ := Γ) _ _ _ _ t t (GaussianGammaFactorialValues.original_C21_factorial i)
  have sumRaw := GaussianNameRingLaws.add_sample_error lowerF upperF (data i a b) (data i a b) t regs.andE₁ regs.andE₂
  have sumFact : Γ ⊢[PRAAx] distanceBounded (qadd L U) F (num 7) (unit t) := by
    ipra_metric_chain [sumRaw, gammaSum, gammaFact] with [constant_at t F]
      using [GaussianNameRingLaws.three, GaussianGammaFactorialValues.data]
  have upper : Γ ⊢[PRAAx] distanceBounded U W two (unit t) := by
    ipra_radius_mono (cross_at _ _ _ _ t t (GaussianEulerIncompleteIntegerFormula.original_upper_integer_formula i a b h))
  have raw := GaussianNamedDifference.difference_distance _ _ _ _ _ _ _ (unit_positive t) sumFact upper
  have cancel : Γ ⊢[PRAAx] qsub (qadd L U) U ≐ L :=
    (GaussianRationalSyntheticDivision.qsub_congr (GaussianReciprocalHorner.qadd_commutative L U) (.eqRefl _)).eqTrans
      (GaussianRationalSyntheticDivision.qadd_sub_cancel U L (original_lower_canonical t i a b))
  have readback := GaussianNamedDifference.sample_error (Γ := Γ) constantF GaussianEulerIncompleteIntegerFormula.formulaF
    F (GaussianEulerIncompleteIntegerFormula.formulaData i a b) t (constant_regular _)
    (GaussianEulerIncompleteIntegerFormula.formula_regular i a b)
  ipra_metric_chain [raw, readback] with [cancel, constant_at t F]

theorem original_lower_integer_formula (i a b : PTm n) (h : Γ ⊢[PRAAx] source a b) : Γ ⊢[PRAAx]
    crossEquivalent lowerF formulaF (data i a b) (formulaData i a b) := by
  apply GaussianNameRingLaws.equivalent_of_envelope _ _ _ _ (num 15)
    (original_regular_names i a b h).andE₁ (formula_regular i a b)
  refine .allI ?_
  have hs : Γ.map Fm.shift ⊢[PRAAx] source (Syn.shift a) (Syn.shift b) := by
    simpa only [Fm.shift,Syn.shift,GaussianEulerIncompleteIntegerDomain.subst_source] using h.shift
  simpa only [GaussianValueNormalizerExtensionality.rawDiagonal,Syn.shift,GaussianEulerIncompleteIntegerDomain.subst_data,
    subst_formulaData,LeanProofs.IPRA.PTm.subst_num] using
    original_diagonal (var 0) (Syn.shift i) (Syn.shift a) (Syn.shift b) hs

theorem actual_original_lower_incomplete_Gamma_integer_formula_closed :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 3
      (source (var 1) (var 2) ⟶ crossEquivalent lowerF formulaF (data (var 0) (var 1) (var 2))
        (formulaData (var 0) (var 1) (var 2))) :=
  closeUniv 3 (.impI (original_lower_integer_formula _ _ _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianEulerIncompleteIntegerLowerFormula
