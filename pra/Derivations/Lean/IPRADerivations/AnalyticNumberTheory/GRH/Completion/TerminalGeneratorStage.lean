import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramSamples
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule

/-! Delay the exact Gram query to pay for a second approximation.
The original integer gap argument applies unchanged at a later
precision. Adding the binary length of a requested denominator
guarantees that denominator on the literal monic solver grid.
The sample caps work with either an inverse derivative certificate
or a direct separation bound for the chosen samples. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExactMonicSampleBounds (samples_length radius_positive)
open GaussianExactMonicSampleSeparation (sourceRadius)
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalFiniteUpperProduct (factorsBounded)
open GaussianRationalSeparatedDeflation (separation)
open GaussianRationalVariableHornerBudget (denominator denominator_positive)
open GaussianScalarListedDiagonal (listBody)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRationalPolynomialBuffers (appendZero)
open GaussianRationalSlackRemoval (precision slack slack_linear squaredNorm squaredRadius)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalGaussianEmbedding (embed)
open RationalMonicEmbeddingDiagonal (sampledValues)
open RationalMonicEmbeddingSlackStage (norm_slack_of_approximate_values)
open RationalMonicEmbeddingStageCap (sampleError correctionList)
open RationalMonicExactEmbeddingCap
  (stageDenominator residualNumerator actual_root_rows polynomial norm_slack_at_exact_samples)
open RationalMonicScalarNorm (norm)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embedded_shape)
open TerminalCrossEntries (allowance)
open TerminalCrossGrid (table comparisons)
open TerminalCrossScalar (ready reduced)

variable {n : ℕ} {Γ : List (Fm PTm n)}

namespace TerminalGeneratorStage

theorem remove (z A B C t : PTm n) (hB : Γ ⊢[PRAAx] le one B)
    (late : Γ ⊢[PRAAx] le (precision z A B C) t) (s : Γ ⊢[PRAAx] slack z A B C t) :
    Γ ⊢[PRAAx] bounded z A B := by
  have linear := le_trans (slack_linear z A B C t hB s) (add_le_add_left _ late)
  have h : Γ ⊢[PRAAx] le (squaredNorm z B) (squaredRadius z A) := by
    ipra_cases (lt_or_le (squaredRadius z A) (squaredNorm z B)) as [bad,ok] with [linear]
    · exact RationalClosure.closure_aux _ bad linear
    · exact ok
  exact bounded_of_cleared z (rawGaussian z) (rawDen z) A B (raw_den_positive z) hB (raw_represents z) h

theorem paid (P t E : PTm n) :
    Γ ⊢[PRAAx] le E (succ P * unit (t+binaryLength E)) := by
  have h := GaussianFactorBudget.power_monotone_length (Γ := Γ) two (binaryLength E) (t+binaryLength E)
    Common.one_le_two (le_add_left _ _)
  exact le_trans (le_trans (binary_length_correct E).andE₁ h)
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (Common.one_le_succ _)))

theorem funded (F G P Q m U V K t E : PTm n) :
    Γ ⊢[PRAAx] le E (stageDenominator F G P Q m U V K (t+binaryLength E)) :=
  paid _ _ _

theorem budget (P t v : PTm n) (hv : Γ ⊢[PRAAx] le one v) :
    let S := succ P * unit t
    Γ ⊢[PRAAx] le (unit t) S ⋏ le (P*unit t) (one*(S*v)) := by
  refine .andI (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (Common.one_le_succ _))) ?_
  exact le_trans (mul_le_mul_right (unit t) (le_succ_self P))
    (le_congr (by ipra_ring) (one_mul _).eqSymm (mul_le_mul_left _ hv))

end TerminalGeneratorStage

namespace TerminalCorrectedGram.Data
local notation "dyadic" => GaussianCoefficientNameBounds.unit

variable (a : Data n)

def delayed (U V E : PTm n) := a.clock a.D U V a.gramCost + binaryLength E
def denominatorAt (W U V E : PTm n) :=
  stageDenominator a.F a.D (a.companion W) (appendZero (a.vector W)) a.degree U V a.gramCost
    (a.delayed U V E)
def sampleList (S : PTm n) :=
  GaussianExactMonicSampleBounds.samples (polynomial a.F a.degree) a.degree S
def rootTable (S : PTm n) :=
  table a.left a.right a.entryDegree a.rowCount a.columnCount (a.sampleList S) a.degree
def rootsAt (W U V E : PTm n) := a.sampleList (a.denominatorAt W U V E)
def tableAt (W U V E : PTm n) := a.rootTable (a.denominatorAt W U V E)

theorem enough (W U V E : PTm n) : Γ ⊢[PRAAx] le E (a.denominatorAt W U V E) :=
  TerminalGeneratorStage.funded _ _ _ _ _ _ _ _ _ _

theorem sample_caps (r L M U V t S : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hh : Γ ⊢[PRAAx] le one a.rowCount) (hr : Γ ⊢[PRAAx] le r a.columnCount)
    (hs : Γ ⊢[PRAAx] sign M) (hv : Γ ⊢[PRAAx] le one V) (ht : Γ ⊢[PRAAx] le (dyadic t) S)
    (pay : Γ ⊢[PRAAx] TerminalGramObservations.price a.columnCount r L M U V)
    (rows : Γ ⊢[PRAAx] TerminalGramObservations.tests (a.rootTable S) a.rowCount
      one one a.columnCount a.degree r L M) :
    Γ ⊢[PRAAx] factorsBounded listBody a.degree (sampledValues a.D a.degree (a.sampleList S))
      (U*dyadic t+a.gramCost*V) (V*dyadic t) := by
  let Z := a.sampleList S
  let d := a.entryDegree+a.entryDegree
  have e := comparisons (Γ := Γ) a.left a.right a.entryDegree a.rowCount a.columnCount Z a.degree t
  have close := TerminalCrossEntries.compare a.F a.D a.degree a.gramTable a.columnCount d
    Z _ (a.rootTable S) a.rowCount one one zero t hm (embedded_shape a.pairing a.columnCount d)
    (reduced a.modulus a.degree a.pairing a.columnCount d hm) ht
    (actual_root_rows a.F a.degree S hm (le_trans (unit_positive _) ht)) e
  exact TerminalGramObservations.factors (a.rootTable S) a.rowCount one one a.columnCount
    a.degree r L M U V (sampledValues a.D a.degree Z) t a.gramCost hh (le_refl _) hr hs hv pay rows close

theorem aggregate_at (r W L M U V E : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hh : Γ ⊢[PRAAx] le one a.rowCount) (hr : Γ ⊢[PRAAx] le r a.columnCount)
    (hs : Γ ⊢[PRAAx] sign M) (hv : Γ ⊢[PRAAx] le one V)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (pay : Γ ⊢[PRAAx] TerminalGramObservations.price a.columnCount r L M U V)
    (rows : Γ ⊢[PRAAx] TerminalGramObservations.tests (a.tableAt W U V E) a.rowCount
      one one a.columnCount a.degree r L M) :
    Γ ⊢[PRAAx] bounded (embed (norm a.F a.D a.degree)) (pw U a.degree) (pw V a.degree) := by
  let t := a.delayed U V E
  let P := a.companion W
  let Q := appendZero (a.vector W)
  let d := a.entryDegree+a.entryDegree
  have h := a.sample_caps r L M U V t (a.denominatorAt W U V E) hm hh hr hs hv
    (allowance a.F a.D P Q a.degree U V a.gramCost t) pay rows
  exact TerminalGeneratorStage.remove _ _ _ _ t (pw_one_le hv a.degree) (le_add_right _ _)
    (norm_slack_at_exact_samples a.F a.D P Q a.degree U V a.gramCost t
      (ready a.modulus a.degree a.pairing a.columnCount d hm) hv (a.bezout W hm sep) h)

def gapError (U V J : PTm n) := sampleError a.F a.D a.degree (sourceRadius (polynomial a.F a.degree))
  (residualNumerator a.F a.degree) (U+a.gramCost*V) J

def gapDenominator (U V E J : PTm n) := succ (a.gapError U V J)*dyadic (a.delayed U V E)

theorem gap_enough (U V E J : PTm n) : Γ ⊢[PRAAx] le E (a.gapDenominator U V E J) :=
  TerminalGeneratorStage.paid _ _ _

theorem aggregate_of_gap (r L M U V E J : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hh : Γ ⊢[PRAAx] le one a.rowCount) (hr : Γ ⊢[PRAAx] le r a.columnCount)
    (hs : Γ ⊢[PRAAx] sign M) (hv : Γ ⊢[PRAAx] le one V) (hj : Γ ⊢[PRAAx] le one J)
    (gap : Γ ⊢[PRAAx] separation (a.sampleList (a.gapDenominator U V E J)) J)
    (pay : Γ ⊢[PRAAx] TerminalGramObservations.price a.columnCount r L M U V)
    (rows : Γ ⊢[PRAAx] TerminalGramObservations.tests (a.rootTable (a.gapDenominator U V E J))
      a.rowCount one one a.columnCount a.degree r L M) :
    Γ ⊢[PRAAx] bounded (embed (norm a.F a.D a.degree)) (pw U a.degree) (pw V a.degree) := by
  let t := a.delayed U V E
  let S := a.gapDenominator U V E J
  let d := a.entryDegree+a.entryDegree
  have paid := TerminalGeneratorStage.budget (Γ := Γ) (a.gapError U V J) t
    (denominator (correctionList a.F a.D a.degree)) (denominator_positive _)
  have hS : Γ ⊢[PRAAx] le one S := le_trans (unit_positive _) paid.andE₁
  have h := a.sample_caps r L M U V t S hm hh hr hs hv paid.andE₁ pay rows
  exact TerminalGeneratorStage.remove _ _ _ _ t (pw_one_le hv a.degree) (le_add_right _ _)
    (norm_slack_of_approximate_values a.F a.D a.degree (a.sampleList S)
      (sourceRadius (polynomial a.F a.degree)) (residualNumerator a.F a.degree) S U V J a.gramCost one t
      (ready a.modulus a.degree a.pairing a.columnCount d hm)
      (samples_length _ _ _) (radius_positive _) hS hv hj (actual_root_rows _ _ _ hm hS)
      gap h paid.andE₂)

#print axioms gap_enough
#print axioms aggregate_of_gap
#print axioms enough
#print axioms aggregate_at

end TerminalCorrectedGram.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
