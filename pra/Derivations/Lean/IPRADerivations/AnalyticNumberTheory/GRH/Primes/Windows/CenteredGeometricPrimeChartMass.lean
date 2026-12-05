import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeMass
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderCenterObservation

/-! Bound the actual chart-centered amplitudes using the observed center
and the coarse-denominator-independent arithmetic cap. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeChartMass

open_ipra
open LeanProofs.IPRA.Analysis
open SignedGammaWindowSelection.Grid (scalarAt)
open CenteredGeometricPrimeMoment (Data)
open CenteredGeometricPrimeModelGuard (scaledDenominator)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open CenteredGeometricPrimeMass
  (massCaps normalized_total_mass primeMassCap uniform_mass_caps_for_harmonic_source)
open SignedGammaGeometricTotalAmplitude (totalAmplitude)
open PrimeRemainderCenterObservation (center withChartCenter chart_center_mass)
open GaussianRationalMetric (bounded)
variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- Bound both amplitudes of the actual chart-centered harmonic source
from its finite center norm and the grid-independent arithmetic cap. -/
theorem total_mass_for_chart_center (data : Data) (stage digits twists : PTm 1) (x T C : PTm n)
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hN : Γ ⊢[PRAAx] le (scalarAt data.horizon x) (scalarAt data.grid.denominator x*T))
    (hq : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.modulus x))
    (hM : Γ ⊢[PRAAx] le one (scalarAt data.arithmetic.mesh x))
    (hCheb : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*
      pw two (two*(two*pw (num 9) (pw (scalarAt data.grid.scale x) (num 3)*T))))
      (scalarAt data.arithmetic.horizon x))
    (hSlope : Γ ⊢[PRAAx] le (scalarAt data.arithmetic.mesh x*succ (scalarAt data.grid.denominator x))
      (scalarAt data.arithmetic.horizon x))
    (hCenter : Γ ⊢[PRAAx] bounded
      (scalarAt (center stage data.arithmetic.modulus data.arithmetic.twist digits twists) x) C one) :
    let g := withChartCenter data stage digits twists
    let a := scalarAt data.grid.scale x
    let A := pw a (num 3)
    let W := totalAmplitude g.grid g.horizon (sourcePos g) x+totalAmplitude g.grid g.horizon (sourceNeg g) x
    Γ ⊢[PRAAx] le (A*W) ((A*T*(primeMassCap a T+C+A*T))*scaledDenominator g x) := by
  intro g a A W
  have centerBound := chart_center_mass data stage digits twists x C hCenter
  have caps : Γ ⊢[PRAAx] massCaps g x (primeMassCap a T) C :=
    uniform_mass_caps_for_harmonic_source g x T C hS hN hM hCheb hSlope centerBound
  exact normalized_total_mass g x T (primeMassCap a T) C hN hq caps

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeChartMass
