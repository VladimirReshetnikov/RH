import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaCommonChartSchedule
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaLeftMellinDetectorPolynomial
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TwistThetaRightMellinPolynomial

/-! Common logarithm cap, Taylor precision and time endpoints for the
single stored Mellin row table. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonMellinChart

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit)
open GaussianRootSchedule (binaryLength binary_length_correct)
open TwistThetaCommonChartMesh (rightMesh detectorRefinement)
open TwistThetaCommonChartSchedule (originStart common_origin_after_detector)
open TwistThetaDetectorGrid (panelCount)
open TwistThetaLeftMellinDetectorPolynomial (taylorPrecision)
open TwistThetaRightCommonInterval (fineStart)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def logCap (H V K T R : PTm n) : PTm n :=
  TwistThetaRightMellinPolynomial.logCap H V+TwistThetaLeftMellinPolynomialGrid.logCap K T R

theorem common_log_paid (H V K T R : PTm n) : Γ ⊢[PRAAx]
    le (TwistThetaRightMellinPolynomial.logCap H V) (logCap H V K T R) ⋏
      le (TwistThetaLeftMellinPolynomialGrid.logCap K T R) (logCap H V K T R) :=
  .andI (le_add_right _ _) (le_add_left _ _)

def commonTaylorPrecision (Tdet Tupper Cleft Cright U : PTm n) : PTm n :=
  taylorPrecision Tdet+binaryLength ((Tupper*(num 7+num 10*Tupper)*Cright+Cleft)*U)

/-- One clock is late enough for the compact detector polynomial and
can pay the entire right origin error together with a supplied additive
error from the chosen suffix or a second approximation. -/
theorem common_taylor_paid (Tdet Tupper Cleft Cright U r : PTm n)
    (late : Γ ⊢[PRAAx] le (commonTaylorPrecision Tdet Tupper Cleft Cright U) r) :
    Γ ⊢[PRAAx] le (taylorPrecision Tdet) r ⋏
      le ((Tupper*(num 7+num 10*Tupper)*Cright+Cleft)*U) (unit r) := by
  let budget := (Tupper*(num 7+num 10*Tupper)*Cright+Cleft)*U
  have hClock : Γ ⊢[PRAAx] le (binaryLength budget) r := le_trans (le_add_left _ _) late
  exact .andI (le_trans (le_add_right _ _) late)
    (le_trans (binary_length_correct budget).andE₁ (GaussianExponentialReference.unit_monotone hClock))

/-- If the full grid reaches time 16, its row count splits into the
exact origin prefix, the refined detector panels, and the remaining
rows. The first sample of the last portion is at time 16. -/
theorem common_time_decomposition (C E T K D eulerMesh H : PTm n)
    (hE : Γ ⊢[PRAAx] le one E) (hT : Γ ⊢[PRAAx] le one T)
    (hK : Γ ⊢[PRAAx] le one K) (hEuler : Γ ⊢[PRAAx] le one eulerMesh)
    (room : Γ ⊢[PRAAx] le (num 16*(E*fineStart C (rightMesh T K D eulerMesh))) H) :
    let start := originStart C E K D eulerMesh
    let count := detectorRefinement C E D eulerMesh*panelCount K T
    Γ ⊢[PRAAx] H ≐ (start+count)+monus H (start+count) := by
  intro start count
  have edge := common_origin_after_detector C E T K D eulerMesh hE hT hK hEuler
  have before : Γ ⊢[PRAAx] le (start+count) H :=
    le_trans (le_succ_self _) (le_congr edge.eqSymm (.eqRefl _) room)
  exact eq_add_of_le before

#print axioms common_log_paid
#print axioms common_taylor_paid
#print axioms common_time_decomposition

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TwistThetaCommonMellinChart
