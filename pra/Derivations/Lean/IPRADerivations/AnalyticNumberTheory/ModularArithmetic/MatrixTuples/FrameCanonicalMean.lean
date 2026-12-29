import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameChartQuotient
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameChartRetraction

/-! # Explicit inclusion and retraction for the computed quotient

No class numbering or section is supplied. Enumerate least representatives
of the support relation, pull back along the resulting class map, and read
the chart average at the representatives. -/

set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.BoundedClasses (classMap repMap)
open RationalCoordinateProjection (rows subst_rows)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {g D E r h : PTm 2} {p t i m x y z : PTm n}

def chartInclusion (g : PTm 2) (p t m y : PTm n) :=
  rows (classMap (chartApart g)) m (chartOrder g p t m y) (chartParameters p t m y)

def chartRetraction (g : PTm 2) (p t m y : PTm n) :=
  coarseMean g (repMap (chartApart g)) p t m (chartOrder g p t m y) y (chartParameters p t m y)

ipra_subst chartInclusion [subst_rows,subst_chartOrder,subst_chartParameters]
ipra_subst chartRetraction [subst_coarseMean,subst_chartOrder,subst_chartParameters]

theorem chart_retract (hp : Γ ⊢[PRAAx] le two p) (ht : Γ ⊢[PRAAx] le two t) (hi : Γ ⊢[PRAAx] lt i t)
    (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z) (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y) :
    let d := chartOrder g p t m y
    Γ ⊢[PRAAx] matEq (matMul (chartRetraction g p t m y) (chartInclusion g p t m y) d m d)
      (identityMat d) d d :=
  coarseMean_pullback hp ht charts (canonical_chart_fibers hp hi paths charts)

theorem chart_project (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t)
    (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z) (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y) :
    let d := chartOrder g p t m y
    Γ ⊢[PRAAx] matEq (matMul (chartInclusion g p t m y) (chartRetraction g p t m y) m d m)
      (lineMean g p t m y) m m :=
  pullback_coarseMean hp charts (canonical_chart_fibers hp hi paths charts)

#print axioms chart_retract
#print axioms chart_project

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
