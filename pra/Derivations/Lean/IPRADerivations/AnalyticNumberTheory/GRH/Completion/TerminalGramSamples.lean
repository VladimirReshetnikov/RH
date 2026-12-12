import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalGramObservations
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCorrectedSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossGrid

/-! Apply aggregate completion at the actual monic solver samples.
The denominator pays for the known remainder in the original crossed
polynomial determinant. The two sampled blocks are computed from the
rational coefficient tables and use the same root at every comparison. -/

set_option autoImplicit false
set_option maxHeartbeats 260000
set_option maxRecDepth 5000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (sign subst_sign)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalPolynomialBuffers (appendZero)
open RationalGaussianEmbedding (embed)
open RationalMonicExactEmbeddingCap (polynomial stageDenominator stage_payments actual_root_rows)
open RationalMonicScalarNorm (norm)
open RationalPolynomialDeterminantTermsGaussianEmbedding (embeddedTable embedded_shape)
open TerminalCrossEntries (charge allowance)
open TerminalCrossGrid (table comparisons)
open TerminalCrossScalar (ready reduced)

namespace TerminalCorrectedGram.Data

variable {n : ℕ} {Γ : List (Fm PTm n)} (a : Data n)

def gramTable := embeddedTable a.pairing a.columnCount (a.entryDegree+a.entryDegree)
def gramCost := charge a.F a.degree a.gramTable a.columnCount (a.entryDegree+a.entryDegree) zero
def gramRoots (W U V : PTm n) :=
  let t := a.clock a.D U V a.gramCost
  let D := stageDenominator a.F a.D (a.companion W) (appendZero (a.vector W)) a.degree U V a.gramCost t
  GaussianExactMonicSampleBounds.samples (polynomial a.F a.degree) a.degree D

def gramSamples (W U V : PTm n) :=
  table a.left a.right a.entryDegree a.rowCount a.columnCount (a.gramRoots W U V) a.degree

def gramTests (r W L M U V : PTm n) :=
  TerminalGramObservations.tests (a.gramSamples W U V) a.rowCount one one a.columnCount a.degree r L M

theorem aggregate (r W L M U V : PTm n) (hm : Γ ⊢[PRAAx] le one a.degree)
    (hh : Γ ⊢[PRAAx] le one a.rowCount) (hr : Γ ⊢[PRAAx] le r a.columnCount)
    (hs : Γ ⊢[PRAAx] sign M) (hv : Γ ⊢[PRAAx] le one V)
    (sep : Γ ⊢[PRAAx] a.separable W)
    (pay : Γ ⊢[PRAAx] TerminalGramObservations.price a.columnCount r L M U V)
    (rows : Γ ⊢[PRAAx] a.gramTests r W L M U V) :
    Γ ⊢[PRAAx] bounded (embed (norm a.F a.D a.degree)) (pw U a.degree) (pw V a.degree) := by
  let t := a.clock a.D U V a.gramCost
  let P := a.companion W
  let Q := appendZero (a.vector W)
  have p := stage_payments (Γ := Γ) a.F a.D P Q a.degree U V a.gramCost t
  have e := comparisons (Γ := Γ) a.left a.right a.entryDegree a.rowCount a.columnCount
    (a.gramRoots W U V) a.degree t
  have close := TerminalCrossEntries.compare a.F a.D a.degree a.gramTable a.columnCount
    (a.entryDegree+a.entryDegree) (a.gramRoots W U V) _ (a.gramSamples W U V) a.rowCount one one zero t
    hm (embedded_shape a.pairing a.columnCount (a.entryDegree+a.entryDegree))
    (reduced a.modulus a.degree a.pairing a.columnCount (a.entryDegree+a.entryDegree) hm)
    (allowance a.F a.D P Q a.degree U V a.gramCost t) (actual_root_rows a.F a.degree (stageDenominator a.F a.D P Q a.degree U V a.gramCost t) hm p.andE₁) e
  let Y := RationalMonicEmbeddingDiagonal.sampledValues a.D a.degree (a.gramRoots W U V)
  have h := TerminalGramObservations.factors (a.gramSamples W U V) a.rowCount one one a.columnCount
    a.degree r L M U V Y t a.gramCost hh (le_refl _) hr hs hv pay rows close
  exact a.estimated a.D W U V a.gramCost hm
    (ready a.modulus a.degree a.pairing a.columnCount (a.entryDegree+a.entryDegree) hm).andE₂.andE₂ hv sep h

#print axioms aggregate

end TerminalCorrectedGram.Data
end LeanProofs.IPRA.AnalyticNumberTheory.GRH
