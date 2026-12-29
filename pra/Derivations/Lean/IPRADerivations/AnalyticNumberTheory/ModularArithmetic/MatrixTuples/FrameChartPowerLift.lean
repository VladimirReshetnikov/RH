import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameCanonicalMean
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalMeanCompression

/-! # Reading a coarse power test from the computed chart quotient

Both compressed actions use the same enumeration derived from the
chart support. Commutation with the mean follows from the cut laws.
The inclusion and retraction are computed from g alone. -/

set_option autoImplicit false
set_option maxHeartbeats 750000
set_option maxRecDepth 22000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Analysis
open RationalEqualizerTrace (cutSystem cutMark powerLift powerLift_of_compression)
open RationalInvariantSubspace (restrict subst_restrict)
open RationalMatrixAlgebra (matEq matMul)
open RationalMetricTraceInequalities (powerTest)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g D E r h : PTm 2}
  {p t i m x y z G A T S c X H B P k : PTm n}

def chartRestriction (g : PTm 2) (p t m y U : PTm n) :=
  restrict (chartInclusion g p t m y) (chartRetraction g p t m y) U m (chartOrder g p t m y)

ipra_subst chartRestriction [subst_restrict,subst_chartInclusion,subst_chartRetraction,subst_chartOrder]

theorem chart_powerLift (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] le two t)
    (hi : Γ ⊢[PRAAx] lt i t) (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y)
    (sys : Γ ⊢[PRAAx] cutSystem G A T S (lineMean g p t m y) c m)
    (mark : Γ ⊢[PRAAx] cutMark A T S X m)
    (act : let d := chartOrder g p t m y
      Γ ⊢[PRAAx] matEq (chartRestriction g p t m y A) (powerTest H B d k) d d)
    (sel : let d := chartOrder g p t m y
      Γ ⊢[PRAAx] matEq (chartRestriction g p t m y X) P d d) :
    Γ ⊢[PRAAx] powerLift A (matMul (lineMean g p t m y) X m m m) m H B P
      (chartInclusion g p t m y) (chartRetraction g p t m y) (chartOrder g p t m y) k :=
  powerLift_of_compression sys mark (chart_retract hp ht hi paths charts)
    (chart_project hp hi paths charts) act sel

#print axioms chart_powerLift

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
