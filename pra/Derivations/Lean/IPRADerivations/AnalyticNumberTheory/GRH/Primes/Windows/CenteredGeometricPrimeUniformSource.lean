import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimePhysicalWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterProgram
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderOriginalCenter
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChosenCenterFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderUniformCenterCap

/-! The chosen finite center pays unsigned original source growth
on the same factorial used in the literal moment. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeUniformSource

open_ipra
open CenteredGeometricPrimeMoment (Data stored_harmonic_slope_bounds)
open CenteredGeometricPrimePhysicalWindow (linearSourceCaps linearSourceRows linear_source_rows)
open PrimeRemainderCenterName (source)
open PrimeRemainderCenterObservation (center)
open PrimeRemainderCenterProgram (original_center_at)
open PrimeRemainderOriginalCenter (withOriginalCenter)
open PrimeRemainderChosenCenterFloor (center_floor_le_chosen)
open PrimeRemainderChosenMeshChart (centerClock)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderTwistOrdinal (table)
open PrimeRemainderUniformCenterCap (cap center_column_bound)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The actual rounded center and harmonic slope give the original
linear source rows with the fixed center cap. -/
theorem linear_rows_at_chosen_center (data : Data) (s J : PTm 1) (x Q : PTm n)
    (hSrc : Γ ⊢[PRAAx] source (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hQ : Γ ⊢[PRAAx] le one Q)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x)) :
    let q := scalarAt data.arithmetic.modulus x
    let d := scalarAt data.arithmetic.twist x
    let a := scalarAt data.grid.scale x
    let K := scalarAt data.grid.order x
    let W := cap q d (scalarAt J x)
    let Z := scalarAt (lastCutoff data.grid data.horizon) x
    let M := scalarAt data.arithmetic.mesh x
    let L := scalarAt data.arithmetic.horizon x
    scalarAt s x = centerClock q (scalarAt J x) a Q K →
    (Γ ⊢[PRAAx] le one M) →
    (Γ ⊢[PRAAx] le (M*succ (scalarAt data.grid.denominator x)) L) →
    (Γ ⊢[PRAAx] le (M*Z) L) →
    (Γ ⊢[PRAAx] le (M*pw two (two*(two*Z))) L) →
    (Γ ⊢[PRAAx] linearSourceRows (withOriginalCenter data s J) x W) := by
  intro q d a K W Z M L readS hM hSlope hZ hCheb
  let z := center s data.arithmetic.modulus data.arithmetic.twist J
    (table data.arithmetic.modulus data.arithmetic.twist)
  let t := centerClock q (scalarAt J x) a Q K
  have read : Γ ⊢[PRAAx] scalarAt z x ≐ center t q d (scalarAt J x) (table q d) := by
    unfold z
    rw [original_center_at, readS]
    exact .eqRefl _
  have rawCap := center_column_bound data z x q d (scalarAt J x) t hSrc
    (center_floor_le_chosen q (scalarAt J x) a Q K ha hQ) read
  have slope := (stored_harmonic_slope_bounds data x hM hSlope).andE₂
  have caps : Γ ⊢[PRAAx] linearSourceCaps (withOriginalCenter data s J) x W :=
    .andI hSrc.andE₁ (.andI hM (.andI hZ (.andI hCheb (.andI (le_congr (add_comm _ _) (.eqRefl _) rawCap) slope))))
  exact linear_source_rows _ x W hS caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeUniformSource
