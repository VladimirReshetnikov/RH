import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedVaryingEulerLogName
import IPRADerivations.AnalyticNumberTheory.GRH.Euler.PrimePowers.RetainedEulerLogarithmicDerivative
import IPRADerivations.Analysis.Names.Arithmetic.GaussianNameRingLaws

/-! Identify the zeroth Euler moment with the logarithmic derivative
from the original first and unweighted strict-right Dirichlet names. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogFirstQuotient

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianRationalHorner (canonical qzero canonical_congr)
open GaussianRationalMetric (distanceBounded qsub)
open GaussianRationalFiniteSum (sum sum_zero sum_canonical)
open GaussianRationalDistanceOrder (distance_congr distance_triangle_same distance_radius_mono_den)
open GaussianRootSchedule (binaryLength binary_length_correct)
open GaussianExponentialReference (unit_monotone)
open GaussianNameEquivalence (crossEquivalent point_at_later)
open GaussianNameRingLaws (equivalent_of_envelope)
open GaussianNameArithmetic (subst_multiplyData subst_multiplyModulus)
open GaussianValueNormalizerExtensionality (rawDiagonal)
open GaussianDyadicPrefixBounds (subst_capLinear)
open GaussianRootSchedule (subst_binaryLength)
open RawCharacterFractionalLogTail (subst_strideBudget)
open RetainedFractionalNameInverse (witness)
open GaussianRationalSyntheticDivision (qmul_congr qsub_congr)
open GaussianRationalReconstruction (qsub_zero_right)
open GaussianRationalQuotientPerturbation (quotient)
open RetainedMobiusRightStripLower (denominatorLinear)
open RetainedVaryingEulerLogCauchy (sampleData recurrenceError)
open RetainedVaryingEulerLogStability (eulerHead)
open RetainedVaryingEulerLogCutoff (cutoffData)
open RetainedVaryingEulerLogRecurrence (nameData namedOrderBody namedCutoff namedClock
  named_cutoff_le_joint named_clock_le_joint subst_factorError)
open RetainedVaryingEulerLogQuotient (euler_moment_against_refined_quotient)
open RetainedVaryingEulerLogCofinal (observationIndex allowance)
open RetainedVaryingEulerLogName (cutoff clock cutoff_pays clock_pays)
open RetainedEulerLogarithmicDerivative (sampled_quotient quotientF quotientData quotient_pointCN cost)
open RawCharacterFractionalLogName (source nameF data sample_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- With no earlier terms, the same triangular identity compares the
actual finite Euler head directly against the named first Dirichlet
moment divided by the named unweighted value. -/
theorem first_quotient_at_cutoff (s q o a b u v den floor X p : PTm n)
    (hs : Γ ⊢[PRAAx] source q o a b den)
    (hX : Γ ⊢[PRAAx] le (namedCutoff s b zero) X)
    (hp : Γ ⊢[PRAAx] le (namedClock s X b zero) p)
    (hPrec : Γ ⊢[PRAAx] le (two*denominatorLinear b) (unit s)) :
    let x := sampleData q o a b u v den floor X p
    let U := ap2 nameF s (data q o a b u v den one)
    let V := ap2 nameF s (data q o a b u v den zero)
    Γ ⊢[PRAAx] distanceBounded (eulerHead zero X p x) (quotient U V) (recurrenceError b zero) (unit s) := by
  intro x U V
  let z := pairT X (pairT (cutoffData p zero x) (nameData s q o a b u v den))
  let S := sum namedOrderBody zero z
  have value : Γ ⊢[PRAAx] canonical (RawCharacterFractionalLogName.sample s q o a b u v den one) := by
    unfold RawCharacterFractionalLogName.sample
    exact sum_canonical _ _ _
  have canon : Γ ⊢[PRAAx] canonical U := canonical_congr (sample_at s q o a b u v den one) value
  have empty : Γ ⊢[PRAAx] S ≐ qzero := GaussianRationalFiniteSum.sum_zero _ _
  have numer : Γ ⊢[PRAAx] qsub U S ≐ U :=
    (qsub_congr (.eqRefl U) empty).eqTrans (qsub_zero_right U canon)
  have step := euler_moment_against_refined_quotient s q o a b u v den floor X zero p hs hX hp hPrec
  exact distance_congr (.eqRefl _) (qmul_congr numer (.eqRefl _)) (.eqRefl _) (.eqRefl _) step

private theorem subst_boundDenominator {m : ℕ} (σ : Fin n → PTm m) (b : PTm n) :
    Syn.subst σ (denominatorLinear b) = denominatorLinear (Syn.subst σ b) := by
  simp only [denominatorLinear,subst_capLinear,PTm.subst_mul,PTm.subst_num,PTm.subst_succ,PTm.subst_zero,one,two]

private theorem subst_witness {m : ℕ} (σ : Fin n → PTm m) (b : PTm n) :
    Syn.subst σ (witness b) = witness (Syn.subst σ b) := by
  simp only [witness,subst_binaryLength,subst_boundDenominator,PTm.subst_mul,PTm.subst_succ,PTm.subst_zero,one,two]

private theorem subst_quotientData {m : ℕ} (σ : Fin n → PTm m) (q o a b u v den : PTm n) :
    Syn.subst σ (quotientData q o a b u v den) =
      quotientData (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ a) (Syn.subst σ b)
        (Syn.subst σ u) (Syn.subst σ v) (Syn.subst σ den) := by
  simp only [quotientData,subst_multiplyData,GaussianNameReciprocal.subst_nameData,
    RawCharacterFractionalLogName.subst_data,subst_witness,PTm.subst_succ,PTm.subst_zero,one]

private def diagonalCost (q o a b u v den : PTm n) : PTm n :=
  recurrenceError b zero+cost q o a b u v den+two

private theorem subst_diagonalCost {m : ℕ} (σ : Fin n → PTm m) (q o a b u v den : PTm n) :
    Syn.subst σ (diagonalCost q o a b u v den) =
      diagonalCost (Syn.subst σ q) (Syn.subst σ o) (Syn.subst σ a) (Syn.subst σ b)
        (Syn.subst σ u) (Syn.subst σ v) (Syn.subst σ den) := by
  simp only [diagonalCost,recurrenceError,cost,RetainedEulerLogarithmicDerivative.costAtGap,
    subst_factorError,subst_boundDenominator,subst_strideBudget,
    GaussianNameReciprocal.subst_R,GaussianNameReciprocal.subst_modulus,GaussianNameReciprocal.subst_nameData,
    RawCharacterFractionalLogName.subst_data,subst_witness,subst_multiplyModulus,PTm.subst_add,PTm.subst_mul,
    PTm.subst_succ,PTm.subst_zero,one,two]

/-- The computed Euler name and the genuine logarithmic derivative
name agree to a fixed dyadic multiplier at every observation. -/
theorem diagonal_estimate (s q o a b u v den floor : PTm n) (hs : Γ ⊢[PRAAx] source q o a b den) :
    let x := RetainedVaryingEulerLogName.data q o a b u v den floor zero
    let y := quotientData q o a b u v den
    let K := diagonalCost q o a b u v den
    Γ ⊢[PRAAx] distanceBounded (ap2 RetainedVaryingEulerLogName.nameF s x) (ap2 quotientF s y) K (unit s) := by
  intro x y K
  let r := observationIndex s b zero
  let X := cutoff s b zero
  let p := clock s X b zero
  let A := pw (allowance b zero) (succ zero)
  let B := two*denominatorLinear b
  let g := binaryLength (A+B)
  have hrs : Γ ⊢[PRAAx] le s r := le_add_right _ _
  have hB : Γ ⊢[PRAAx] le B (unit r) :=
    le_trans (le_add_left B A)
      (le_trans (binary_length_correct (A+B)).andE₁ (unit_monotone (le_add_left g s)))
  have hX : Γ ⊢[PRAAx] le (namedCutoff r b zero) X := le_trans (named_cutoff_le_joint r b zero zero (le_refl _)) (cutoff_pays s s b zero (le_refl _))
  have hp : Γ ⊢[PRAAx] le (namedClock r X b zero) p := le_trans (named_clock_le_joint r X b zero zero (le_refl _)) (clock_pays s s X b zero (le_refl _))
  have raw := first_quotient_at_cutoff r q o a b u v den floor X p hs hX hp hB
  have compare := distance_triangle_same _ _ _ _ _ _ (unit_positive r) raw (sampled_quotient r q o a b u v den hs hB)
  have weakened := distance_radius_mono_den (unit_positive s) (unit_monotone hrs) compare
  have late := point_at_later quotientF y s r (quotient_pointCN q o a b u v den hs) hrs
  exact distance_congr (RetainedVaryingEulerLogName.sample_at s q o a b u v den floor zero).eqSymm
    (.eqRefl _) (.eqRefl _) (.eqRefl _)
    (distance_triangle_same _ _ _ _ _ _ (unit_positive s) weakened late)

/-- The actual zeroth Euler name is the same Gaussian value as the
original strict-right named logarithmic quotient. -/
theorem named_quotient_agreement (q o a b u v den floor : PTm n) (hs : Γ ⊢[PRAAx] source q o a b den) :
    Γ ⊢[PRAAx] crossEquivalent RetainedVaryingEulerLogName.nameF quotientF
      (RetainedVaryingEulerLogName.data q o a b u v den floor zero) (quotientData q o a b u v den) := by
  apply equivalent_of_envelope _ _ _ _ (diagonalCost q o a b u v den)
    (RetainedVaryingEulerLogName.name_pointCN q o a b u v den floor zero hs)
    (quotient_pointCN q o a b u v den hs)
  refine .allI ?_
  let sh (t : PTm n) := Syn.shift t
  let Δ := Γ.map Fm.shift
  have h : Δ ⊢[PRAAx] source (sh q) (sh o) (sh a) (sh b) (sh den) := by
    simpa only [Δ,sh,Fm.shift,Syn.shift,RawCharacterFractionalLogName.subst_source] using hs.shift
  simpa only [rawDiagonal,sh,Δ,Syn.shift,RetainedVaryingEulerLogName.subst_data,subst_diagonalCost,
    subst_quotientData,PTm.subst_zero] using
    diagonal_estimate (var 0) (sh q) (sh o) (sh a) (sh b) (sh u) (sh v) (sh den) (sh floor) h

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedVaryingEulerLogFirstQuotient
