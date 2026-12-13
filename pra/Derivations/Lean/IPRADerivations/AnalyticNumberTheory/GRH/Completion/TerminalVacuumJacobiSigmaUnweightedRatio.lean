import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalVacuumJacobiSigmaChartModulus

/-! Form the native quotient of the normalized sigma section itself
by the physical step. Reordering the three named factors identifies
its product with the weight as the previously analyzed ratio. -/

set_option autoImplicit false
set_option maxHeartbeats 320000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaUnweightedRatio

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianEuclideanDistanceName (pointCN)
open GaussianNameArithmetic (multiplyF multiplyData multiply_fast)
open GaussianNameEquivalence (crossEquivalent)
open TerminalVacuumJacobiSigmaChartIdentity (stepF stepData ratioF ratio sectionF sectionData)
open TerminalVacuumJacobiSigmaNormalize (sigmaF sigma sigma_name weightF weight weight_name)
open TerminalVacuumJacobiSignedGeometry (size)

variable {n : ℕ} {Γ : List (Fm PTm n)}

abbrev quotientF : PR 2 := multiplyF stepF sigmaF
def quotient (m d H : PTm n) (u v : ZT n) :=
  multiplyData stepF sigmaF (stepData m d u v) (sigma m d H u v)

private theorem step_name (m d : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v)) :
    Γ ⊢[PRAAx] pointCN stepF (stepData m d u v) :=
  TerminalVacuumJacobiReciprocalStepName.point_name d _ u v (Common.one_le_mul _ _ hm Common.one_le_two) hd step

theorem quotient_name (m d H : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v)) :
    Γ ⊢[PRAAx] pointCN quotientF (quotient m d H u v) :=
  multiply_fast _ _ _ _ (step_name _ _ _ _ hm hd step) (sigma_name _ _ _ _ _ hm hd)

theorem weighted_quotient (m d H : PTm n) (u v : ZT n)
    (hm : Γ ⊢[PRAAx] le one m) (hd : Γ ⊢[PRAAx] le (num 5) d)
    (step : Γ ⊢[PRAAx] le one (size u v)) :
    Γ ⊢[PRAAx] crossEquivalent (multiplyF weightF quotientF) ratioF
      (multiplyData weightF quotientF (weight m d H u v) (quotient m d H u v))
      (ratio m d H u v) := by
  ipra_name_ring with [step_name m d u v hm hd step,weight_name m d H u v hm hd,
    sigma_name m d H u v hm hd] using [quotientF,quotient,ratioF,ratio,sectionF,sectionData]

#print axioms quotient_name
#print axioms weighted_quotient

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalVacuumJacobiSigmaUnweightedRatio
