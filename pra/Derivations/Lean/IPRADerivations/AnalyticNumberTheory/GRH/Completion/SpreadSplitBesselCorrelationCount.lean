import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianFixedAxis
import IPRADerivations.Analysis.RationalArithmetic.Embeddings.GaussianScaledReading
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassRationalCorrelation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitBesselRationalRead
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitCorrelationRatio

/-! # The exact reference correlation in rational coordinates

Each reference value is real. Reading its first component therefore
preserves the whole correlation and its integer numerator. -/

set_option autoImplicit false
set_option maxHeartbeats 720000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel

open_ipra exports
open LeanProofs.IPRA.Analysis
open GaussianEulerDecayRealSamples (fixed_axis_embedding)
open GaussianRationalConjugation (point point_congr point_zero)
open GaussianRationalHorner (qzero)
open GaussianRationalSyntheticBounds (natCode)
open GaussianRationalSyntheticDivision (qmul_congr)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed subst_embed scaled_reading)
open RationalGaussianRealPart (realBody embedBody)
open RationalSignedPairing (embedded_correlations embeddedEntries embeddedRow subst_embeddedRow)
open SpreadClassMass (unit_real subst_table)
open SpreadDualVolume (dimension subst_dimension upper)
open SpreadKrylov (cut_before cut_after)
open SpreadSingular (survivors)
open SpreadSplit.Dilation (key subst_key slot)
open SpreadSingular (groupWord)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem rationalAt_fixed (p r k f i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    Γ ⊢[PRAAx] point (rationalAt p r k f i) ≐ rationalAt p r k f i := by
  let u := slot p r k f (groupWord p (dimension r k) f i)
  dsimp only [rationalAt]
  ipra_cases (lt_or_le u (pw p (upper r k*f))) as [hit,miss] with [hp]
  · have e := cut_before (SpreadClassMass.unitPhase p zero
      (Dilation.phase p r k f (groupWord p (dimension r k) f i))) qzero hit
    exact (point_congr e).eqTrans ((unit_real _ _ _ hp).eqTrans e.eqSymm)
  · have e := cut_after (SpreadClassMass.unitPhase p zero
      (Dilation.phase p r k f (groupWord p (dimension r k) f i))) qzero miss
    exact (point_congr e).eqTrans (point_zero.eqTrans e.eqSymm)

theorem real_phase (p r k f d i : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let y := key p r k f d
    Γ ⊢[PRAAx] inst2 normalizedPhase i y ≐ inst2 (embedBody (realBody normalizedPhase)) i y := by
  intro y
  simp only [embedBody,realBody,inst2,subst_embed,subst_fstT]
  have e := rational_at (Γ := Γ) p r k f d i
  exact (fixed_axis_embedding _ ((point_congr e).eqTrans
    ((rationalAt_fixed _ _ _ _ _ hp).eqTrans e.eqSymm))).eqSymm

def referenceCorrelation (p r k f d : PTm n) :=
  let N := dimension r k
  let G := survivors p N f
  let y := key p r k f d
  RationalSignedPairing.correlations conjugate (realBody normalizedPhase) G G (pairT (parameters p N f) y) y

theorem reference_embedding (p r k f d : PTm n) (hp : Γ ⊢[PRAAx] le two p) :
    let N := dimension r k
    let G := survivors p N f
    let y := key p r k f d
    Γ ⊢[PRAAx] SpreadClassMass.correlations normalizedPhase conjugate G G (parameters p N f) y ≐
      embed (referenceCorrelation p r k f d) := by
  apply embedded_correlations
  unfold embeddedEntries
  ipra_enter [_hg] with [hp] using [subst_embeddedRow,subst_table,subst_key]
  unfold embeddedRow
  ipra_enter [_hi] with [hp] using [subst_table,subst_inst3,subst_inst2,subst_key,
    GaussianRationalHorner.subst_qmul,GaussianRationalConjugation.subst_point]
  exact (SpreadClassMass.entry_at normalizedPhase conjugate _ _ _ _ _).eqTrans (qmul_congr (point_congr (real_phase _ _ _ _ _ _ hp))
    (real_phase _ _ _ _ _ _ hp))

theorem reference_count (p r k f d : PTm n) (pr : Γ ⊢[PRAAx] Primes.prime p) :
    Γ ⊢[PRAAx] multiply (natCode (basisDen p r k f)) (referenceCorrelation p r k f d) ≐
      natCode (basisSum p r k f) :=
  scaled_reading ((qmul_congr (.eqRefl _) (reference_embedding _ _ _ _ _ pr.andE₁).eqSymm).eqTrans
    (normalized_count p r k f d pr))

#print axioms rationalAt_fixed
#print axioms real_phase
#print axioms reference_embedding
#print axioms reference_count

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit.Bessel
