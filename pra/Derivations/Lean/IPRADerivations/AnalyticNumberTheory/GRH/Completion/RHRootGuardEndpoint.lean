import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHRootGuardGap
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHEndpoint

/-!
# `RiemannIPRA.RH` from the crossed-root cut of the principal split at modulus one

`RHEndpointUnit.rh_of_unit_reports` derives `[] ⊢ RiemannIPRA.RH` from the two principal reports
`computedPowerReport 1 n n`, `computedPowerReport 1 n (2n)` (`n = t + 100`, `cutoff`) and the two
retained scans. Each principal report is used once, to derive the left certificate bit
`leftCertificateBit 1 n y = 1` (`computed_power_two_cutoff_certificates`); the bit is used once,
in `RetainedPrincipalMarkedCut.principal_marked_cut_of_certificate`, to derive the crossed-root cut
`RHRootGuardCut.markedCut n y 1`; the cut is used once, in
`RetainedPrincipalReportCenterBound.principal_right_distance_from_center_at`, to bound the residue
sum of the crossed roots, which gives the bound of the principal sample about its pole centre
(`RHRootGuardAverage.principalAverageBound n y 1`). The modules `RHRootGuardCut`,
`RHRootGuardAverage`, `RHRootGuardAggregate` and `RHRootGuardGap` restate that chain with the cut,
respectively the bound, as the hypothesis. This module closes it at the modulus `1`.

Proved, with `unitContext = [rangeGuards 0 (var 0)]` (the two range guards at degree one):

* `progression_gap_of_bounds`: for a modulus `q` with `1 ≤ q ≤ n`, the two principal average bounds
  and the two retained scans give the signed two-cutoff comparison of the column of `q`;
* `excess_zero_of_unit_bounds`, `rh_of_unit_bounds`: `[] ⊢ RiemannIPRA.RH` from
  `principalAverageBound n n 1` and `principalAverageBound n (2n) 1` in `unitContext` (the retained
  scans hold at the modulus `1`, `RHEndpointCharacters.retained_report_at_one`);
* `rh_of_root_clearance`: `[] ⊢ RiemannIPRA.RH` from `markedCut n n 1` and `markedCut n (2n) 1` in
  `unitContext`.

`markedCut n y 1` says: every root `r` of the returned split of the stored Taylor table of
`(s − 1) ζ(s)` (the list `principalRoots 1 J T`, `J = reportJT 1 y`, `T = reportLT n`) that lies in
the closed report rectangle `X/S ≤ Re ≤ 2`, `|Im| ≤ U/S` has `Re ≤ 1/2 + 1/(16 T)`. No source floor
and no certificate bit is assumed.

Not proved: `markedCut cutoff cutoff one` and `markedCut cutoff (two*cutoff) one` in `unitContext`.
They are the hypotheses `cutN`, `cut2N` of `rh_of_root_clearance`, and its only hypotheses.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHRootGuardEndpoint

open_ipra
open ComparatorHarmonicProgressions (progression_floor_gap_of_harmonic)
open ComparatorProgressionWeights (progressionFloorGap)
open RetainedStrictLeftReport (remainingOutsideWideOrdinate report_accepted_of_wide_ordinate)
open RHEndpointCore (rangeGuards precision floorAllowance)
open RHEndpointUnit (cutoff unitContext precision_counts harmonic_allowance_le excess_zero_of_unit_gap)
open RHEndpointCharacters (retained_report_at_one)
open RHEndpoint (cutoff_ge)
open RHRootGuardCut (markedCut)
open RHRootGuardAverage (principalAverageBound average_bound_of_cut)
open RHRootGuardGap (harmonic_gap_of_bounds)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-- **The divisor column of a modulus from its two principal average bounds.** For `1 ≤ q ≤ n`, the
two principal average bounds and the two retained scans at the modulus `q`, at the cutoffs `n` and
`2n` on the scale of `n`, give the signed two-cutoff comparison of the column of `q` at the
precision and the allowance of the degree offset `d`. -/
theorem progression_gap_of_bounds (d t q : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hqN : Γ ⊢[PRAAx] le q (cutoffTm t))
    (pN : Γ ⊢[PRAAx] principalAverageBound (cutoffTm t) (cutoffTm t) q)
    (p2N : Γ ⊢[PRAAx] principalAverageBound (cutoffTm t) (two*cutoffTm t) q)
    (rN : Γ ⊢[PRAAx] remainingOutsideWideOrdinate (cutoffTm t) (cutoffTm t) q)
    (r2N : Γ ⊢[PRAAx] remainingOutsideWideOrdinate (cutoffTm t) (two*cutoffTm t) q) :
    Γ ⊢[PRAAx] progressionFloorGap (precision d t) (cutoffTm t) q (floorAllowance d t) :=
  let counts := precision_counts (Γ := Γ) d t
  let gap := progression_floor_gap_of_harmonic (precision d t) (cutoffTm t) q _
    (harmonic_gap_of_bounds zero zero (cutoffTm t) q (precision d t)
      (le_add_left (num 100) t) hq hqN (Common.one_le_succ _) counts.andE₁ counts.andE₂ (zero_le _)
      (zero_le _) pN p2N (report_accepted_of_wide_ordinate _ _ q hq rN)
      (report_accepted_of_wide_ordinate _ _ q hq r2N))
  let cap := harmonic_allowance_le (Γ := Γ) d t
  .andI (le_trans gap.andE₁ (add_le_add_left _ cap))
    (le_trans gap.andE₂ (add_le_add_left _ cap))

/-- **The matrix at degree one from the two principal average bounds at modulus one.** -/
theorem excess_zero_of_unit_bounds (t : PTm k)
    (pN : (rangeGuards zero t :: Γ) ⊢[PRAAx] principalAverageBound (cutoffTm t) (cutoffTm t) one)
    (p2N : (rangeGuards zero t :: Γ) ⊢[PRAAx]
      principalAverageBound (cutoffTm t) (two*cutoffTm t) one) :
    Γ ⊢[PRAAx] app Riemann.RiemannIPRA.excess (five zero zero zero (succ zero) t) ≐ zero :=
  excess_zero_of_unit_gap t (progression_gap_of_bounds zero t one (le_refl one)
    (le_trans (Common.one_le_succ (num 99)) (le_add_left (num 100) t)) pN p2N
    (retained_report_at_one (cutoffTm t) (cutoffTm t))
    (retained_report_at_one (cutoffTm t) (two*cutoffTm t)))

/-- **`RiemannIPRA.RH` from the two principal average bounds at modulus one.** -/
theorem rh_of_unit_bounds
    (pN : unitContext ⊢[PRAAx] principalAverageBound cutoff cutoff one)
    (p2N : unitContext ⊢[PRAAx] principalAverageBound cutoff (two*cutoff) one) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  .allI (excess_zero_of_unit_bounds (Γ := []) (var 0) pN p2N)

/-- The cutoff is at most the doubled cutoff. -/
theorem cutoff_le_double : unitContext ⊢[PRAAx] le cutoff (two*cutoff) :=
  le_congr (one_mul _) (.eqRefl _) (mul_le_mul_right cutoff Common.one_le_two)

/-- The modulus one is at most the cutoff. -/
theorem one_le_cutoff : unitContext ⊢[PRAAx] le one cutoff :=
  le_trans (Common.one_le_succ (num 99)) cutoff_ge

/-- **`RiemannIPRA.RH` from the crossed-root cut at modulus one.** If, at the cutoffs `n` and `2n`,
every root of the principal split in the closed report rectangle has real part at most
`1/2 + 1/(16 T)`, then `[] ⊢ RiemannIPRA.RH`. -/
theorem rh_of_root_clearance
    (cutN : unitContext ⊢[PRAAx] markedCut cutoff cutoff one)
    (cut2N : unitContext ⊢[PRAAx] markedCut cutoff (two*cutoff) one) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_unit_bounds
    (average_bound_of_cut cutoff cutoff one cutoff_ge (le_refl _) cutoff_le_double (le_refl one)
      one_le_cutoff cutN)
    (average_bound_of_cut cutoff (two*cutoff) one cutoff_ge cutoff_le_double (le_refl _) (le_refl one)
      one_le_cutoff cut2N)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHRootGuardEndpoint
