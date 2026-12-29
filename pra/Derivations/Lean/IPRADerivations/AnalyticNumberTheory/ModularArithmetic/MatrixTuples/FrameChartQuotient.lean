import IPRADerivations.Foundations.BoundedClassMaps
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameChartClasses
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.FrameChartRelation

/-! # The coarse quotient computed from the line destinations

Number the classes of the chart relation by their least representatives.
This choice produces a chart factorization from the original maps. -/

set_option autoImplicit false
set_option maxHeartbeats 790000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle

open_ipra exports
open LeanProofs.IPRA.Foundations
open BoundedClasses (classMap repMap class_eq class_bound class_section related_section)

variable {n : ℕ} {Γ : List (Fm PTm n)} {g D E r h : PTm 2} {p t i m x y z j Z N : PTm n}

def chartOrder (g : PTm 2) (p t m y : PTm n) :=
  BoundedClasses.size (chartApart g) m (chartKeys p t y)

def chartParameters (p t m y : PTm n) := pairT m (chartKeys p t y)

ipra_subst chartOrder [BoundedClasses.subst_size,subst_chartKeys]
ipra_subst chartParameters [subst_chartKeys]

theorem routesTo_at (fit : Γ ⊢[PRAAx] routesTo g N m x) (hz : Γ ⊢[PRAAx] lt Z N) :
    Γ ⊢[PRAAx] lt (inst2 g Z x) m := by
  ipra_elim fit at Z with [hz] using [routesTo,subst_inst2]

theorem chartClass_of_laws (laws : Γ ⊢[PRAAx] BoundedClasses.laws (chartApart g) m (chartKeys p t y))
    (fit : Γ ⊢[PRAAx] routesTo g (pw p t) m (pairT j y)) (hj : Γ ⊢[PRAAx] lt j m) :
    Γ ⊢[PRAAx] chartClass g (classMap (chartApart g)) p t j y (chartParameters p t m y) := by
  unfold chartClass
  ipra_enter [hz,nz] with [laws,fit,hj] using [BoundedClasses.subst_laws,subst_chartKeys,subst_routesTo,
    subst_inst2,subst_chartParameters]
  exact (class_eq laws hj (routesTo_at fit hz) (chartRelated_of_hit (chartRow_hit hz nz (.eqRefl _)))).eqSymm

theorem canonical_chart_fibers (hp : Γ ⊢[PRAAx] le two p) (hi : Γ ⊢[PRAAx] lt i t)
    (paths : Γ ⊢[PRAAx] linePaths g r h p t i m x y z)
    (charts : Γ ⊢[PRAAx] lineCharts g D E p t m y) :
    Γ ⊢[PRAAx] chartFibers g (classMap (chartApart g)) (repMap (chartApart g)) p t m
      (chartOrder g p t m y) y (chartParameters p t m y) := by
  have laws := chart_equivalence hp hi paths charts
  refine .andI (class_section _ _ _) ?_
  ipra_enter [hj] with [laws,charts] using [BoundedClasses.subst_laws,subst_lineCharts,subst_chartClass,
    subst_chartKeys,subst_chartOrder,subst_chartData,subst_chartParameters,subst_inst2]
  exact .andI (class_bound laws hj) (.andI (chartClass_of_laws laws (lineCharts_at charts hj).andE₁ hj)
    (hit_of_chartRelated (related_section laws hj)))

#print axioms routesTo_at
#print axioms chartClass_of_laws
#print axioms canonical_chart_fibers

end LeanProofs.IPRA.AnalyticNumberTheory.ModularArithmetic.PackedRectangle
