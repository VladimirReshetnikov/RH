import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelGridMesh
import IPRADerivations.AnalyticNumberTheory.GRH.ChangedLevel.Reports.ChangedLevelInflatedGridMargin
import IPRADerivations.AnalyticNumberTheory.GRH.Certificates.Reports.GeneratedVertexNormSamples
import IPRADerivations.AnalyticNumberTheory.GRH.Contours.Rectangles.OneSidedReportScaleTerms
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.RightLine.PrincipalRightGridFormula
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorPrescribedAcceptance
import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalIntegerNormalization

/-! Shared report-scale terms (`scaleH`, `scaleD`, `scaleS`, `scaleF`, `floorTerm`, `sampleArray`). -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportScales

open_ipra
open LeanProofs.IPRA.Analysis
open CountedGridResolutionTerm (resolutionT)
open GeneratedVertexNormSamples (vertexSamples)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRightGridFormula (denominatorT firstT samplingPrecisionT)
open RationalIntegerNormalization (normalize)

variable {n : ℕ}

def scaleH (q y : PTm n) : PTm n := reportJT q y+num 8
def scaleD (q y N : PTm n) : PTm n := resolutionT q (reportLT N) (scaleH q y)
def scaleS (q y N : PTm n) : PTm n := denominatorT q (reportLT N) (scaleH q y) (scaleD q y N)
def scaleF (q y N : PTm n) : PTm n := firstT q (reportLT N) (scaleH q y) (scaleD q y N)
def floorTerm (D : PTm n) : PTm n := normalize (ZT.ofNat one) (D*D)
def sampleArray (q J D S H i j : PTm n) : PTm n := vertexSamples q J (samplingPrecisionT D) S H i j

ipra_subst scaleH [OneSidedReportScaleTerms.subst_reportJT]
ipra_subst scaleD [PrincipalTaylorPrescribedAcceptance.subst_resolutionT,
  OneSidedReportScaleTerms.subst_reportLT, subst_scaleH]
ipra_subst scaleS [PrincipalRightGridFormula.subst_denominatorT,
  OneSidedReportScaleTerms.subst_reportLT, subst_scaleH, subst_scaleD]
ipra_subst scaleF [PrincipalRightGridFormula.subst_firstT,
  OneSidedReportScaleTerms.subst_reportLT, subst_scaleH, subst_scaleD]
ipra_subst floorTerm [RationalIntegerNormalization.subst_normalize, ZT.subst, ZT.ofNat]
ipra_subst sampleArray [vertexSamples, GeneratedVertexNormSamples.subst_samples,
  ChangedLevelGridMesh.subst_centeredVertex, ChangedLevelInflatedGridMargin.subst_samplingPrecisionT]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RetainedReportScales
