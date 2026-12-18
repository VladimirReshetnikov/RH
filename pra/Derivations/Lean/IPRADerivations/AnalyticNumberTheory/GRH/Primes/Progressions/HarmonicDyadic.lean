import IPRADerivations.AnalyticNumberTheory.PrimeNumberTheorem.Moduli.HarmonicDyadic

/-!
Backward-compatibility wrapper re-exporting the general harmonic/dyadic comparison module
`AnalyticNumberTheory/PrimeNumberTheorem/Moduli/HarmonicDyadic.lean` under
`LeanProofs.IPRA.AnalyticNumberTheory.GRH`.
-/

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

export LeanProofs.IPRA.AnalyticNumberTheory.HarmonicDyadic
  (harmonicLogNumerator harmonic_log_numerator_mono harmonic_log_numerator_telescope
   harmonic_log_numerator_read_weight harmonic_log_numerator_mul_bounds
   harmonic_log_numerator_pow_bounds harmonic_dyadic_floor_bounds harmonic_dyadic_unit_bounds
   harmonic_dyadic_floor_mesh_bounds harmonicDyadicMesh harmonicDyadicHorizon
   harmonic_dyadic_floor_at_cutoff)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
