import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameChartPowerLift
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameGeneratorCut
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSectionCompression
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuotientAction

/-! # Reading coarse power tests and generators directly at least representatives

In `FrameCanonicalMean`, the chart retraction is `L = S e` where `S` reads
one least representative per equivalence class of the chart support and `e`
is the normalized line mean. For any operator commuting with `e`, restricting
via `(V, L)` equals restricting directly via `(V, S)` without averaging. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (embeds)
open LeanProofs.IPRA.Foundations.BoundedClasses (classMap repMap class_section)
open GaussianPolynomialDeterminantTerms (cell)
open RationalArgmin (rationalEq)
open RationalCoordinateProjection (rows subst_rows rows_section quotient_restrict_at)
open RationalEqualizerTrace (cutSystem cutMark generatorCut generatorMark meanRestriction
  powerLift mean_fixes_inclusion restrict_mean_eq_section powerLift_of_section_compression
  meanRestriction_of_section meanRestriction_of_generator_section)
open RationalInvariantSubspace (restrict subst_restrict)
open RationalMatrixAlgebra (identityMat matEq matEq_refl matMul)
open RationalMetricTraceInequalities (powerTest)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g D E r h : PTm 2}
  {p t i m x y z G A T S c δ K X H B P U aIdx bIdx k : PTm n}

def chartSection (g : PTm 2) (p t m y : PTm n) :=
  rows (repMap (chartApart g)) (chartOrder g p t m y) m (chartParameters p t m y)

def chartSectionRestriction (g : PTm 2) (p t m y U : PTm n) :=
  restrict (chartInclusion g p t m y) (chartSection g p t m y) U m (chartOrder g p t m y)

ipra_subst chartSection [subst_rows,subst_chartOrder,subst_chartParameters]
ipra_subst chartSectionRestriction [subst_restrict,subst_chartInclusion,subst_chartSection,subst_chartOrder]

theorem chartSection_embeds (g : PTm 2) (p t m y : PTm n) :
    Γ ⊢[PRAAx] embeds (repMap (chartApart g)) (classMap (chartApart g))
      (chartOrder g p t m y) m (chartParameters p t m y) :=
  class_section _ _ _

theorem chartSection_retract (g : PTm 2) (p t m y : PTm n) :
    let d := chartOrder g p t m y
    Γ ⊢[PRAAx] matEq (matMul (chartSection g p t m y) (chartInclusion g p t m y) d m d)
      (identityMat d) d d :=
  rows_section (chartSection_embeds g p t m y)

theorem chartRestriction_eq_section (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y)
    (ue : Γ ⊢[PRAAx] RationalCyclicAction.commutes U (lineMean g p t m y) m) :
    let d := chartOrder g p t m y
    Γ ⊢[PRAAx] matEq (chartRestriction g p t m y U) (chartSectionRestriction g p t m y U) d d := by
  have ev := mean_fixes_inclusion (chart_retract hp ht hi paths charts)
    (chart_project hp hi paths charts)
  exact restrict_mean_eq_section (matEq_refl _ _ _) ev ue

theorem chartSectionRestriction_at (U : PTm n)
    (ha : Γ ⊢[PRAAx] lt aIdx (chartOrder g p t m y))
    (hb : Γ ⊢[PRAAx] lt bIdx (chartOrder g p t m y)) :
    Γ ⊢[PRAAx] rationalEq
      (cell (chartSectionRestriction g p t m y U) aIdx bIdx)
      (cell (matMul U (chartInclusion g p t m y) m m (chartOrder g p t m y))
        (inst2 (repMap (chartApart g)) aIdx (chartParameters p t m y)) bIdx) :=
  quotient_restrict_at U (chartSection_embeds g p t m y) ha hb

theorem chart_powerLift_of_section (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y)
    (sys : Γ ⊢[PRAAx] cutSystem G A T S (lineMean g p t m y) c m)
    (mark : Γ ⊢[PRAAx] cutMark A T S X m)
    (act : let d := chartOrder g p t m y
      Γ ⊢[PRAAx] matEq (chartSectionRestriction g p t m y A) (powerTest H B d k) d d)
    (sel : let d := chartOrder g p t m y
      Γ ⊢[PRAAx] matEq (chartSectionRestriction g p t m y X) P d d) :
    Γ ⊢[PRAAx] powerLift A (matMul (lineMean g p t m y) X m m m) m H B P
      (chartInclusion g p t m y) (chartRetraction g p t m y) (chartOrder g p t m y) k :=
  powerLift_of_section_compression sys mark
    (chart_retract hp ht hi paths charts) (chart_project hp hi paths charts)
    (matEq_refl _ _ _) act sel

theorem chart_meanRestriction_of_section (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y)
    (ke : Γ ⊢[PRAAx] RationalCyclicAction.commutes K (lineMean g p t m y) m)
    (xe : Γ ⊢[PRAAx] RationalCyclicAction.commutes X (lineMean g p t m y) m)
    (act : let d := chartOrder g p t m y
      Γ ⊢[PRAAx] matEq (chartSectionRestriction g p t m y K) B d d)
    (sel : let d := chartOrder g p t m y
      Γ ⊢[PRAAx] matEq (chartSectionRestriction g p t m y X) P d d) :
    Γ ⊢[PRAAx] meanRestriction K (lineMean g p t m y) X m B P
      (chartInclusion g p t m y) (chartRetraction g p t m y) (chartOrder g p t m y) :=
  meanRestriction_of_section (chart_retract hp ht hi paths charts)
    (chart_project hp hi paths charts) (matEq_refl _ _ _) ke xe act sel

theorem chart_meanRestriction_of_generator (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y)
    (cut : Γ ⊢[PRAAx] generatorCut G K T S (lineMean g p t m y) c δ m)
    (mark : Γ ⊢[PRAAx] generatorMark G K T X m)
    (act : let d := chartOrder g p t m y
      Γ ⊢[PRAAx] matEq (chartSectionRestriction g p t m y K) B d d)
    (sel : let d := chartOrder g p t m y
      Γ ⊢[PRAAx] matEq (chartSectionRestriction g p t m y X) P d d) :
    Γ ⊢[PRAAx] meanRestriction K (lineMean g p t m y) X m B P
      (chartInclusion g p t m y) (chartRetraction g p t m y) (chartOrder g p t m y) :=
  meanRestriction_of_generator_section cut mark (chart_retract hp ht hi paths charts)
    (chart_project hp hi paths charts) (matEq_refl _ _ _) act sel

#print axioms chartSection_embeds
#print axioms chartSection_retract
#print axioms chartRestriction_eq_section
#print axioms chartSectionRestriction_at
#print axioms chart_powerLift_of_section
#print axioms chart_meanRestriction_of_section
#print axioms chart_meanRestriction_of_generator

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
