import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaNormalize
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaEndpoint

/-! The normalized local section equals the actual scaled chart
difference divided by the fixed derivative. This identity precedes
division by the step and holds even for a zero displacement. -/

set_option autoImplicit false
set_option maxHeartbeats 520000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaChartIdentity

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent)
open TerminalVacuumJacobiChartOverlap (gF gData tF)
open TerminalVacuumJacobiHermitianSection (factorData factor_name)
open TerminalVacuumJacobiQuotientName (differenceF)
open TerminalVacuumJacobiSigmaChartZero (inverseF inverseData)
open TerminalVacuumJacobiSigmaEndpoint (numerator sigma_numerator)
open TerminalVacuumJacobiSigmaName (candidate_name twisted_name)
open TerminalVacuumJacobiSigmaNormalize (weightF weight weight_name sigmaF sigma sigma_name scalarF scalar
  damping_name undo_name undo_damping)
open TerminalVacuumJacobiSigmaShiftChart (weighted weightedF weightedData)
open TerminalVacuumJacobiSigmaUniformUnit (inverse_name)
open TerminalVacuumJacobiSignedGeometry (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sectionF : PR 2 := multiplyF weightF sigmaF
def sectionData (m d H : PTm n) (u v : ZT n) :=
  multiplyData weightF sigmaF (weight m d H u v) (sigma m d H u v)

theorem section_name (m d H : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] pointCN sectionF (sectionData m d H u v) :=
  multiply_fast _ _ _ _ (weight_name m d H u v hm hd) (sigma_name m d H u v hm hd)

theorem section_identity (m d H : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d) :
    Γ ⊢[PRAAx] crossEquivalent sectionF (multiplyF inverseF differenceF)
      (sectionData m d H u v) (multiplyData inverseF differenceF (inverseData d H) (numerator m d H u v)) := by
  have hN := Common.one_le_mul _ _ Common.one_le_two hm
  have hg := TerminalVacuumJacobiGaugeName.point_name (two*m) d (m*H) u v hN hd
  have h := sigma_numerator m d H u v hm hd
  have hw := weighted m d u v hm hd
  have hn : Γ ⊢[PRAAx] pointCN differenceF (numerator m d H u v) := by ipra_name_regular with [h]
  ipra_name_ring with [h,hw,hn,hg,factor_name (two*m) d u v hN hd,candidate_name m d u v hm hd,
    twisted_name m d u v hm hd,damping_name d H hd,undo_name d H hd,undo_damping d H hd,inverse_name d H hd]
    using [sectionF,sectionData,weightF,weight,sigmaF,sigma,scalarF,scalar,weightedF,weightedData,gData,gF]

abbrev stepF : PR 2 := TerminalVacuumJacobiReciprocalStepName.nameF
def stepData (m d : PTm n) (u v : ZT n) := TerminalVacuumJacobiReciprocalStepName.nameData d (m*two) u v
def ratioF : PR 2 := multiplyF stepF sectionF
def ratio (m d H : PTm n) (u v : ZT n) :=
  multiplyData stepF sectionF (stepData m d u v) (sectionData m d H u v)

theorem ratio_identity (m d H : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v)) :
    Γ ⊢[PRAAx] crossEquivalent ratioF TerminalVacuumJacobiSigmaUniformUnit.nameF
      (ratio m d H u v) (TerminalVacuumJacobiSigmaUniformUnit.data m d H u v) := by
  have hs : Γ ⊢[PRAAx] pointCN stepF (stepData m d u v) :=
    TerminalVacuumJacobiReciprocalStepName.point_name d _ u v (Common.one_le_mul _ _ hm Common.one_le_two) hd step
  have h := section_identity m d H u v hm hd
  have hn : Γ ⊢[PRAAx] pointCN differenceF (numerator m d H u v) := by
    ipra_name_regular with [sigma_numerator m d H u v hm hd]
  ipra_name_ring with [hs,h,hn,inverse_name d H hd,section_name m d H u v hm hd]
    using [ratioF,ratio,stepF,stepData,TerminalVacuumJacobiSigmaUniformUnit.nameF,
      TerminalVacuumJacobiSigmaUniformUnit.data,TerminalVacuumJacobiSigmaUniformUnit.qF,
      TerminalVacuumJacobiSigmaUniformSlope.slope,TerminalVacuumJacobiQuotientName.nameF,
      TerminalVacuumJacobiQuotientName.nameData,numerator]

#print axioms section_name
#print axioms section_identity
#print axioms ratio_identity

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaChartIdentity
