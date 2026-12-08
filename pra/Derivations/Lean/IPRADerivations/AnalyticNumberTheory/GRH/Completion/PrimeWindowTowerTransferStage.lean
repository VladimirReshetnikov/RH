import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerScheduleClassSum
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.PrimeWindowTowerModelDefect

/-!
# Inequalities between the scheduled terms that the transfer to a vertex uses

The terms are those of `PrimeWindowTowerScheduleClassSum`: the mesh exponent `beta`, the precision
`precision`, the stage `tableStage` of the nonprincipal tables.

* `uniform_stage_monotone`: `uniformStage M e J 1 ≤ uniformStage M e J S` for `1 ≤ S`.
* `table_stage_uniform`, `table_stage_clock`: the scheduled stage `tableStage M e J N g ρ` is at
  least `uniformStage M e J 1` and at least `clock 0`. These are the two stage floors of
  `PrimeWindowTowerModelNewman.newman_model_error`.
* `rho_le_beta`, `unit_rho_le_mesh`: `ρ ≤ β` and `2^ρ ≤ 2^β`.
* `unit_rho_le_precision`: `2^ρ ≤ 2^p` for the scheduled precision `p`.
* `derivative_cap_positive`, `disk_le_scheduled_radius`: `N ≤ scheduledRadius q N`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTransferStage

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.DemandClosure (maximum_le maximum_left maximum_right)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRationalHorner (positive_product)
open GaussianRootSchedule (binaryLength binary_length_correct binary_length_minimal)
open PrimeWindowTowerGuardStage (uniformStage)
open PrimeWindowTowerModelDefect (scheduledRadius)
open PrimeWindowTowerScheduleClassSum (beta precision precision_mesh sigma tableStage)
open PrimeWindowTowerScheduleTerms (accuracy meshExponent)
open RetainedTaylorEvaluationName (clock)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The binary length is monotone. -/
theorem binary_length_monotone {x y : PTm n} (h : Γ ⊢[PRAAx] le x y) :
    Γ ⊢[PRAAx] le (binaryLength x) (binaryLength y) := by
  refine .orE (lt_or_le (binaryLength y) (binaryLength x)) ?_ Prf.hyp0
  exact .botE _ (.impE (binary_length_minimal x (binaryLength y) Prf.hyp0)
    (le_trans h.wk (binary_length_correct y).andE₁))

/-- **The uniform stage is monotone in the mesh.** -/
theorem uniform_stage_monotone (M e J S : PTm n) (hS : Γ ⊢[PRAAx] le one S) :
    Γ ⊢[PRAAx] le (uniformStage M e J one) (uniformStage M e J S) := by
  have dp : Γ ⊢[PRAAx] le
      (PrimeWindowRealScheduledDerivative.derivativePrecision (pw M e) J one)
      (PrimeWindowRealScheduledDerivative.derivativePrecision (pw M e) J S) := by
    unfold PrimeWindowRealScheduledDerivative.derivativePrecision
    exact binary_length_monotone (mul_le_mul_left two (mul_le_mul_right _ hS))
  have floor : Γ ⊢[PRAAx] le (PrimeWindowRealScheduledLogDerivative.stageFloor M e J one)
      (PrimeWindowRealScheduledLogDerivative.stageFloor M e J S) :=
    add_le_add_right _ (add_le_add_right _ (add_le_add_left _ dp))
  exact maximum_le (le_trans floor (maximum_left _ _)) (maximum_right _ _)

/-- **The scheduled stage is above the uniform stage of the mesh `1`.** -/
theorem table_stage_uniform (M e J N g ρ : PTm n) :
    Γ ⊢[PRAAx] le (uniformStage M e J one) (tableStage M e J N g ρ) :=
  le_trans (uniform_stage_monotone M e J _ (unit_positive _)) (le_add_left _ _)

/-- **The scheduled stage is above the clock of the precision `0`.** -/
theorem table_stage_clock (M e J N g ρ : PTm n) :
    Γ ⊢[PRAAx] le (clock zero) (tableStage M e J N g ρ) :=
  le_trans (add_le_add_right _ (zero_le _)) (le_add_right _ _)

/-- **The accuracy is at most the mesh exponent.** -/
theorem rho_le_beta (M e J N g ρ : PTm n) : Γ ⊢[PRAAx] le ρ (beta M e J N g ρ) :=
  le_trans (le_add_right ρ _)
    (le_trans (le_add_right _ _) (le_trans (le_add_left _ _) (le_add_right _ g)))

theorem unit_rho_le_mesh (M e J N g ρ : PTm n) :
    Γ ⊢[PRAAx] le (unit ρ) (unit (beta M e J N g ρ)) :=
  unit_monotone (rho_le_beta M e J N g ρ)

/-- **The accuracy is at most the scheduled precision.** -/
theorem unit_rho_le_precision (M e J H N g ρ : PTm n) :
    Γ ⊢[PRAAx] le (unit ρ) (unit (precision M e J H N g ρ)) :=
  unit_monotone (le_trans (rho_le_beta M e J N g ρ)
    (le_trans (le_add_right _ _) (precision_mesh M e J H N g ρ)))

/-- The derivative cap of a level is positive. -/
theorem derivative_cap_positive (q : PTm n) :
    Γ ⊢[PRAAx] le one (PrimeWindowNearOneDerivativeBound.derivativeCap q) :=
  positive_product _ _
    (positive_product _ _ Common.one_le_two (Common.one_le_succ _))
    (le_trans (Common.one_le_succ _) (le_add_right _ _))

/-- **The radius of the disk about the pole is at most the scheduled radius.** -/
theorem disk_le_scheduled_radius (q N : PTm n) : Γ ⊢[PRAAx] le N (scheduledRadius q N) := by
  have cap := derivative_cap_positive (Γ := Γ) q
  have step : Γ ⊢[PRAAx] le N (num 16*(PrimeWindowNearOneDerivativeBound.derivativeCap q*N)) := by
    ipra_le 15 * 𝔞 (PrimeWindowNearOneDerivativeBound.derivativeCap q) * 𝔞 N + sl cap * 𝔞 N
  exact le_trans step (le_add_right _ _)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.PrimeWindowTowerTransferStage
