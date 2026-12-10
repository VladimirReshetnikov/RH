import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Left.RetainedLeftExteriorFold850
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Horizontal.RetainedHorizontalMarkSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRadiusMark
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedSelectedMeshSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.RetainedRectangleRootSelection

/-! Shared transparent abbreviations for the marked rectangle `(S, X, U)` of a root list `R`. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMarkedGeometryDefs

open_ipra
open RetainedHorizontalMarkSearch (findMark)
open RetainedLeftBinMask (mask)
open RetainedLeftCommonCharge (chargeBody chargeDenominator)
open RetainedLeftExteriorFold850 (computedBinTable)
open RetainedLeftWeightedScore (reportBudget reportScoreBody reportScoreData)
open RetainedRadiusMark (radiusMark)
open RetainedRectangleRootSelection (meshDenominator leftNumerator heightNumerator)
open RetainedSelectedMeshSchedule (reportHeightDivisions reportLeftDivisions)

variable {n : ℕ}

abbrev markedDenominator (R J y h : PTm n) : PTm n :=
  meshDenominator (reportLeftDivisions R J y h) (reportHeightDivisions R)

abbrev markedLeft (q J y h R : PTm n) : PTm n :=
  let N := reportLeftDivisions R J y h
  leftNumerator N (reportHeightDivisions R)
    (RetainedLeftMarkAggregate.findMark (reportScoreBody mask chargeBody)
      (reportScoreData J h R N chargeDenominator q (computedBinTable J R true) (computedBinTable J R false))
      J R N (reportBudget chargeBody J h R q))

abbrev markedHeight (q J y h R : PTm n) : PTm n :=
  heightNumerator J (reportLeftDivisions R J y h) (reportHeightDivisions R)
    (findMark q J R (radiusMark J R true) (radiusMark J R false))

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedMarkedGeometryDefs
