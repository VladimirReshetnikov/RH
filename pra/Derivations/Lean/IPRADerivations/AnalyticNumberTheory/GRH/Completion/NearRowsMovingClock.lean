import IPRADerivations.AnalyticNumberTheory.GRH.Completion.NearRowsMeshBudget
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairedSourceConfiguration

/-! The moving harmonic grid pays the prime and logarithm comparison
from its rational entry precision. No additional minimum clock is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 480000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMovingClock

open_ipra
open LeanProofs.IPRA.Analysis
open CenteredGeometricPrimeMoment (Data)
open CharacterRootPhaseCutoffs (phasePrecisionFloor)
open GammaEulerConstantName (mesh)
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open GaussianRootSchedule (binaryLength)
open NearRowsMeshBudget (fixed paid)
open PrimeRemainderPairedSourceConfiguration
open PrimeRemainderRationalEntrySchedule (entryError entryPrecision)
open PrimeRemainderSharedEulerClocks (laterLogClock laterHarmonicHorizon harmonic_horizon_payments)
open PrimeRemainderSharedSourceStages (stages withSourceStages source_stages_at)
open PrimeRemainderZerothGridSchedule (cutoffExponent)
open RetainedCharacterColumnCancellation (relativeColumnPrecision)
open RetainedReportRadiusBudget (binary_length_ge_of_unit binary_length_le_of_unit)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem length_bound (a e k R : PTm n) (ha : Γ ⊢[PRAAx] le two a)
    (he : Γ ⊢[PRAAx] le e a) (hk : Γ ⊢[PRAAx] le k (pw a e)) :
    Γ ⊢[PRAAx] le (num 3*succ (binaryLength k)) (cutoffExponent (pw a (num 3)) R) := by
  have log := binary_length_le_of_unit k (a*e)
    (le_trans hk (le_congr (.eqRefl _) (pw_pow two a e)
      (pw_le_pw e (le_trans (le_succ_self a) (RationalClosure.succ_le_two_pow a)))))
  have sq := le_trans log (mul_le_mul_left a he)
  have cube := mul_le_mul_left (a*a) ha
  have eq : Γ ⊢[PRAAx] pw a (num 3) ≐ (a*a)*a :=
    (pw_succ a two).eqTrans (congrMul (Common.pw_two a) (.eqRefl _))
  unfold cutoffExponent
  ipra_rw [eq]
  ipra_le! with [sq,cube,Common.mul_le_mul ha ha]

theorem capacity (q d a Q X u r pMin S c D LMin L H : PTm n)
    (hs : Γ ⊢[PRAAx] le (num 3*succ L) c) :
    let p := laterLogClock q d a Q X u (entryPrecision r (unit c)) pMin
    (Γ ⊢[PRAAx] le (laterHarmonicHorizon p S (unit c) D LMin) H) →
    (Γ ⊢[PRAAx] fixed (mesh p) H L) := by
  intro p hh
  have hC := unit_positive (Γ := Γ) c
  have pos : Γ ⊢[PRAAx] le one (entryError (unit c)) := by
    ipra_pos with [hC] using [entryError]
  have bits := binary_length_ge_of_unit (unit c*entryError (unit c)) c
    (le_congr (Common.mul_one_right _) (.eqRefl _) (mul_le_mul_left _ pos))
  have hc : Γ ⊢[PRAAx] le c (entryPrecision r (unit c)) := le_trans bits (le_add_left _ _)
  have hp : Γ ⊢[PRAAx] le (entryPrecision r (unit c)) p := by
    ipra_le! using [p,laterLogClock,phasePrecisionFloor,relativeColumnPrecision]
  have hL : Γ ⊢[PRAAx] le L c := by ipra_le! with [hs]
  have mh := (harmonic_horizon_payments (Γ := Γ) p S (unit c) D LMin).andE₂.andE₂.andE₂.andE₁
  exact paid _ _ L p (le_trans hs (le_trans hc hp)) (.eqRefl _)
    (le_trans (mul_le_mul_left _ (unit_monotone hL)) (le_trans mh hh))

theorem stage (data : Data) (Q W demand u pMin fMin LMin : PTm 1) (x e k H : PTm n)
    (ha : Γ ⊢[PRAAx] le two (scalarAt data.grid.scale x))
    (he : Γ ⊢[PRAAx] le e (scalarAt data.grid.scale x))
    (hk : Γ ⊢[PRAAx] le k (pw (scalarAt data.grid.scale x) e))
    (hh : Γ ⊢[PRAAx] le (scalarAt (stages data Q W demand u pMin fMin LMin).arithmeticHorizon x) H) :
    let g := withSourceStages data Q W demand u pMin fMin LMin
    Γ ⊢[PRAAx] fixed (scalarAt g.arithmetic.mesh x) H (binaryLength k) := by
  intro g
  have vals := source_stages_at data Q W demand u pMin fMin LMin x
  rw [vals.2.2.1] at hh
  unfold g
  rw [vals.2.2.2]
  exact capacity _ _ _ _ _ _ _ _ _ _ _ _ _ _ (length_bound _ _ _ _ ha he hk) hh

theorem paired (s : Inputs) (x e k : PTm n)
    (ha : Γ ⊢[PRAAx] le two (scalarAt s.geometry.scale x))
    (he : Γ ⊢[PRAAx] le e (scalarAt s.geometry.scale x))
    (hk : Γ ⊢[PRAAx] le k (pw (scalarAt s.geometry.scale x) e)) :
    let g := (originalSource s s.leftModulus).arithmetic
    Γ ⊢[PRAAx] fixed (scalarAt g.mesh x) (scalarAt g.horizon x) (binaryLength k) := by
  intro g
  exact stage (seed s s.leftModulus) (fineDenominator s) (centerBound s) (scanDemand s)
    (eulerStage s s.leftModulus) (logMinimum s) s.rootMin s.harmonicMin x e k
    (scalarAt (harmonicHorizon s) x) ha he hk (harmonic_horizons_paid s x).andE₁

#print axioms paired

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsMovingClock
