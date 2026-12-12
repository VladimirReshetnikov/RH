import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramSamples
import IPRADerivations.Analysis.Polynomials.RootFinding.Adequacy.GaussianRootSchedule

/-! Delay the exact Gram query to pay for a second approximation.
The original integer gap argument applies unchanged at a later
precision. Adding the binary length of a requested denominator
guarantees that denominator on the literal monic solver grid. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalL1 (rawGaussian rawDen raw_den_positive raw_represents)
open GaussianRationalMetric (bounded bounded_of_cleared)
open GaussianRationalPolynomialBuffers (appendZero)
open GaussianRationalSlackRemoval (precision slack slack_linear squaredNorm squaredRadius)
open GaussianRootSchedule (binaryLength binary_length_correct)
open RationalGaussianEmbedding (embed)
open RationalMonicExactEmbeddingCap
  (stageDenominator stage_payments actual_root_rows polynomial norm_slack_at_exact_samples)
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

theorem funded (F G P Q m U V K t E : PTm n) :
    Γ ⊢[PRAAx] le E (stageDenominator F G P Q m U V K (t+binaryLength E)) := by
  have h := GaussianFactorBudget.power_monotone_length (Γ := Γ) two (binaryLength E) (t+binaryLength E)
    Common.one_le_two (le_add_left _ _)
  exact le_trans (le_trans (binary_length_correct E).andE₁ h)
    (le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right _ (Common.one_le_succ _)))

end TerminalGeneratorStage

namespace TerminalCorrectedGram.Data

variable (a : Data n)

def delayed (U V E : PTm n) := a.clock a.D U V a.gramCost + binaryLength E
def denominatorAt (W U V E : PTm n) :=
  stageDenominator a.F a.D (a.companion W) (appendZero (a.vector W)) a.degree U V a.gramCost
    (a.delayed U V E)
def rootsAt (W U V E : PTm n) :=
  GaussianExactMonicSampleBounds.samples (polynomial a.F a.degree) a.degree (a.denominatorAt W U V E)
def tableAt (W U V E : PTm n) :=
  table a.left a.right a.entryDegree a.rowCount a.columnCount (a.rootsAt W U V E) a.degree

theorem enough (W U V E : PTm n) : Γ ⊢[PRAAx] le E (a.denominatorAt W U V E) :=
  TerminalGeneratorStage.funded _ _ _ _ _ _ _ _ _ _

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
  let Z := a.rootsAt W U V E
  let d := a.entryDegree+a.entryDegree
  have p := stage_payments (Γ := Γ) a.F a.D P Q a.degree U V a.gramCost t
  have e := comparisons (Γ := Γ) a.left a.right a.entryDegree a.rowCount a.columnCount Z a.degree t
  have close := TerminalCrossEntries.compare a.F a.D a.degree a.gramTable a.columnCount d
    Z _ (a.tableAt W U V E) a.rowCount one one zero t hm (embedded_shape a.pairing a.columnCount d)
    (reduced a.modulus a.degree a.pairing a.columnCount d hm)
    (allowance a.F a.D P Q a.degree U V a.gramCost t)
    (actual_root_rows a.F a.degree (a.denominatorAt W U V E) hm p.andE₁) e
  let Y := RationalMonicEmbeddingDiagonal.sampledValues a.D a.degree Z
  have h := TerminalGramObservations.factors (a.tableAt W U V E) a.rowCount one one a.columnCount
    a.degree r L M U V Y t a.gramCost hh (le_refl _) hr hs hv pay rows close
  exact TerminalGeneratorStage.remove _ _ _ _ t (pw_one_le hv a.degree) (le_add_right _ _)
    (norm_slack_at_exact_samples a.F a.D P Q a.degree U V a.gramCost t
      (ready a.modulus a.degree a.pairing a.columnCount d hm) hv (a.bezout W hm sep) h)

#print axioms enough
#print axioms aggregate_at

end TerminalCorrectedGram.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
