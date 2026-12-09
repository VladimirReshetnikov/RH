import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHEndpointCore
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.RetainedCharacterPerronGRHEndpoint

/-!
# The closed judgment `RiemannIPRA.RH` from the reports at modulus one

`RiemannIPRA.RH` is `∀ t, excess(0, 0, 0, 1, t) = 0`: the sentence `RiemannIPRA.GRH` with the
degree offset `d₀` fixed to `0`, that is degree `m = d₀ + 1 = 1`. `RHEndpointCore` derives the
matrix at `(d, t)` from the signed two-cutoff comparison of the divisor columns `q ∣ d + 1`. The
only divisor of `1` is `1`, so at `d = 0` one column is left, and the receiver of the reports
(`RetainedCharacterPerronReportEndpoint.harmonic_gap_of_accepted_retained_reports`) is needed at
the modulus `q = 1` only. The modulus is not quantified anywhere in this module: the degree is the
term `0 + 1` and the divisor is the term `1`.

Notation: `n = t + 100` (`cutoffTm t`), `D = precision 0 t = 1 + 2 (K(n) + K(2n))`,
`b = 1 + blog (2n)`, `W_D(y, 1) = progressionWeight D y 1` the sum of `blog (p^D)` over the retained
prime powers `p^a ≤ y` (all of them: the residue test `p^a ≡ 1 (mod 1)` always holds).

Proved, for arbitrary `t` and context `Γ`:

* `divisor_gaps_of_unit`: if `m = 1`, the comparison `progressionFloorGap D y 1 C` of the column of
  the divisor `1` gives the comparison of every divisor column of `m`;
* `precision_counts`, `harmonic_allowance_le`: the two side conditions of the receiver, for an
  arbitrary degree offset: `K(n), K(2n) ≤ precision d t`, and the harmonic allowance
  `45500 (isqrt n + 1) b²` with its four units per retained row fits `floorAllowance d t`;
* `progression_gap_of_reports`: for a modulus `q` with `1 ≤ q ≤ n`, the two principal reports
  `computedPowerReport q n n`, `computedPowerReport q n (2n)` and the two retained scans
  `remainingOutsideWideOrdinate n n q`, `remainingOutsideWideOrdinate n (2n) q` give
  `progressionFloorGap (precision d t) n q (floorAllowance d t)`;
* `excess_zero_of_unit_gap`, `excess_zero_of_unit_reports`: `excess(0, 0, 0, 1, t) = 0` from the
  column comparison at the divisor `1`, and from the four reports at the modulus `1`, each derived
  under `rangeGuards 0 t`;
* `rh_of_unit_gap`, `rh_of_unit_reports`: `[] ⊢ RiemannIPRA.RH` from the same inputs at `t = var 0`
  in the context `unitContext = [rangeGuards 0 (var 0)]`.

Not proved: the four reports at the modulus `1` (hypotheses `pN`, `p2N`, `rN`, `r2N`), respectively
the column comparison at the divisor `1` (hypothesis `h`). `RHEndpointCharacters` proves the two
retained scans at the modulus `1`; `RHEndpoint` composes.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHEndpointUnit

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.DivisorSplit (pos_of_dvd)
open LeanProofs.IPRA.DiophantineNumberTheory.Coprime (eq_one_of_dvd_one)
open ComparatorHarmonicProgressions (progression_floor_gap_of_harmonic)
open ComparatorProgressionWeights (progressionBody progressionWeight progressionFloorGap)
open CountedDiskPrincipalAllModuliRealReport (computedPowerReport
  computed_power_two_cutoff_certificates)
open PrimePowerCutoffTable (retainedCount subst_cutoffTable subst_retainedCount)
open RetainedCharacterPerronAnalyticPayment (reportScale)
open RetainedCharacterPerronReportEndpoint (harmonic_gap_of_accepted_retained_reports)
open RetainedStrictLeftReport (remainingOutsideWideOrdinate report_accepted_of_wide_ordinate)
open RHEndpointCore (rangeGuards precision floorAllowance excess_zero_of_divisor_gaps)

variable {k : ℕ} {Γ : List (Fm PTm k)}

/-! ### The divisor columns of the degree one -/

private theorem shift_weight_one (D y : PTm k) :
    Syn.shift (progressionWeight D y (succ zero)) =
      progressionWeight (Syn.shift D) (Syn.shift y) (succ zero) := by
  simp only [progressionWeight, Syn.shift, subst_ap2, subst_pairT, subst_retainedCount,
    subst_cutoffTable, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]

private theorem shift_double (y : PTm k) : Syn.shift (num 2*y) = num 2*Syn.shift y := by
  simp only [Syn.shift, PTm.subst_mul, PTm.subst_num]

private theorem shift_eq_one {a : PTm k} (h : Γ ⊢[PRAAx] a ≐ succ zero) :
    Γ.map Fm.shift ⊢[PRAAx] Syn.shift a ≐ succ zero := by
  simpa only [Syn.shift, ConciseIPRA.PTm.subst_succ, ConciseIPRA.PTm.subst_zero]
    using Order.shift_eq h

private theorem shift_forward {a b c : PTm k} (h : Γ ⊢[PRAAx] le a (num 2*b+c)) :
    Γ.map Fm.shift ⊢[PRAAx] le (Syn.shift a) (num 2*Syn.shift b+Syn.shift c) := by
  simpa only [Syn.shift, PTm.subst_add, PTm.subst_mul, PTm.subst_num] using Order.shift_le h

private theorem shift_backward {a b c : PTm k} (h : Γ ⊢[PRAAx] le (num 2*a) (b+c)) :
    Γ.map Fm.shift ⊢[PRAAx] le (num 2*Syn.shift a) (Syn.shift b+Syn.shift c) := by
  simpa only [Syn.shift, PTm.subst_add, PTm.subst_mul, PTm.subst_num] using Order.shift_le h

/-- Under one binder, the weight of the column of the divisor `1` is the weight of the column of
any divisor that equals `1`. -/
private theorem weight_at_unit {Δ : List (Fm PTm (k+1))} (D y : PTm k) {q : PTm (k+1)}
    (hq : Δ ⊢[PRAAx] q ≐ succ zero) :
    Δ ⊢[PRAAx] Syn.shift (progressionWeight D y (succ zero)) ≐
      progressionWeight (Syn.shift D) (Syn.shift y) q := by
  rw [shift_weight_one]
  exact congrAp2 (sumF progressionBody) (.eqRefl _)
    (congrPairT (.eqRefl _) (congrPairT (.eqRefl _) hq.eqSymm))

/-- **The divisor columns of the degree one.** If `m = 1`, the signed two-cutoff comparison of the
column of the divisor `1` is the comparison of every divisor column of `m`. -/
theorem divisor_gaps_of_unit {m D y C : PTm k} (hm : Γ ⊢[PRAAx] m ≐ one)
    (h : Γ ⊢[PRAAx] progressionFloorGap D y one C) :
    Γ ⊢[PRAAx] Fm.all (dvd (var 0) (Syn.shift m) ⟶
      progressionFloorGap (Syn.shift D) (Syn.shift y) (var 0) (Syn.shift C)) := by
  refine .allI (.impI ?_)
  have d1 := dvd_congr (shift_eq_one hm).wk (Prf.hyp0 : (dvd (var 0) (Syn.shift m) :: Γ.map Fm.shift) ⊢[PRAAx] _)
  have q1 := eq_one_of_dvd_one (pos_of_dvd (Common.pos_of_one_le (le_refl one)) d1) d1
  have a := weight_at_unit D y q1
  have b := shift_double y ▸ weight_at_unit D (num 2*y) q1
  exact .andI (le_congr b (congrAdd (congrMul (.eqRefl _) a) (.eqRefl _)) (shift_forward h.andE₁).wk)
    (le_congr (congrMul (.eqRefl _) a) (congrAdd b (.eqRefl _)) (shift_backward h.andE₂).wk)

/-! ### The side conditions of the receiver -/

/-- The precision pays one unit for every retained row at either cutoff. -/
theorem precision_counts (d t : PTm k) :
    Γ ⊢[PRAAx] le (retainedCount (cutoffTm t)) (precision d t) ⋏
      le (retainedCount (two*cutoffTm t)) (precision d t) :=
  .andI (by ipra_le! with [degree_one_le (Γ := Γ) d] using [precision])
    (by show Γ ⊢[PRAAx] le (retainedCount (num 2*cutoffTm t)) (precision d t)
        ipra_le! with [degree_one_le (Γ := Γ) d] using [precision])

/-- The harmonic allowance, scaled by the precision, with four units for each retained row, fits
the allowance of one divisor column. -/
theorem harmonic_allowance_le (d t : PTm k) :
    Γ ⊢[PRAAx] le (precision d t*(num 45500*reportScale (cutoffTm t)) +
        num 4*(retainedCount (cutoffTm t)+retainedCount (num 2*cutoffTm t)))
      (floorAllowance d t) := by
  have hs : Γ ⊢[PRAAx] le one (isqrt (cutoffTm t)) :=
    Isqrt.le_of_sq_le (le_congr (one_mul one).eqSymm (.eqRefl _) (by ipra_le! using [cutoffTm]))
  show Γ ⊢[PRAAx] le (precision d t*(num 45500*(succ (isqrt (cutoffTm t))*
    (succ (blog (num 2*cutoffTm t))*succ (blog (num 2*cutoffTm t))))) +
    num 4*(retainedCount (cutoffTm t)+retainedCount (num 2*cutoffTm t))) (floorAllowance d t)
  ipra_le! with [degree_one_le (Γ := Γ) d, hs] using [precision, floorAllowance]

/-! ### From the reports at one modulus to its divisor column -/

/-- **The divisor column of a modulus from its four reports.** For `1 ≤ q ≤ n`, the two principal
reports and the two retained scans at the modulus `q`, at the cutoffs `n` and `2n` on the scale of
`n`, give the signed two-cutoff comparison of the column of `q` at the precision and the allowance
of the degree offset `d`. -/
theorem progression_gap_of_reports (d t q : PTm k)
    (hq : Γ ⊢[PRAAx] le one q) (hqN : Γ ⊢[PRAAx] le q (cutoffTm t))
    (pN : Γ ⊢[PRAAx] computedPowerReport q (cutoffTm t) (cutoffTm t))
    (p2N : Γ ⊢[PRAAx] computedPowerReport q (cutoffTm t) (two*cutoffTm t))
    (rN : Γ ⊢[PRAAx] remainingOutsideWideOrdinate (cutoffTm t) (cutoffTm t) q)
    (r2N : Γ ⊢[PRAAx] remainingOutsideWideOrdinate (cutoffTm t) (two*cutoffTm t) q) :
    Γ ⊢[PRAAx] progressionFloorGap (precision d t) (cutoffTm t) q (floorAllowance d t) :=
  let counts := precision_counts (Γ := Γ) d t
  let principal := computed_power_two_cutoff_certificates q _ hq (le_add_left (num 100) t) (.andI pN p2N)
  let gap := progression_floor_gap_of_harmonic (precision d t) (cutoffTm t) q _
    (harmonic_gap_of_accepted_retained_reports zero zero (cutoffTm t) q (precision d t)
      (le_add_left (num 100) t) hq hqN (Common.one_le_succ _) counts.andE₁ counts.andE₂ (zero_le _)
      (zero_le _) principal.andE₁ principal.andE₂ (report_accepted_of_wide_ordinate _ _ q hq rN)
      (report_accepted_of_wide_ordinate _ _ q hq r2N))
  let cap := harmonic_allowance_le (Γ := Γ) d t
  .andI (le_trans gap.andE₁ (add_le_add_left _ cap))
    (le_trans gap.andE₂ (add_le_add_left _ cap))

/-! ### The matrix of `RiemannIPRA.RH` -/

/-- **The matrix at degree one from the column of the divisor one.** -/
theorem excess_zero_of_unit_gap (t : PTm k)
    (h : (rangeGuards zero t :: Γ) ⊢[PRAAx]
      progressionFloorGap (precision zero t) (cutoffTm t) one (floorAllowance zero t)) :
    Γ ⊢[PRAAx] app Riemann.RiemannIPRA.excess (five zero zero zero (succ zero) t) ≐ zero :=
  excess_zero_of_divisor_gaps zero t (divisor_gaps_of_unit (zero_add _) h)

/-- **The matrix at degree one from the four reports at modulus one.** -/
theorem excess_zero_of_unit_reports (t : PTm k)
    (pN : (rangeGuards zero t :: Γ) ⊢[PRAAx] computedPowerReport one (cutoffTm t) (cutoffTm t))
    (p2N : (rangeGuards zero t :: Γ) ⊢[PRAAx]
      computedPowerReport one (cutoffTm t) (two*cutoffTm t))
    (rN : (rangeGuards zero t :: Γ) ⊢[PRAAx]
      remainingOutsideWideOrdinate (cutoffTm t) (cutoffTm t) one)
    (r2N : (rangeGuards zero t :: Γ) ⊢[PRAAx]
      remainingOutsideWideOrdinate (cutoffTm t) (two*cutoffTm t) one) :
    Γ ⊢[PRAAx] app Riemann.RiemannIPRA.excess (five zero zero zero (succ zero) t) ≐ zero :=
  excess_zero_of_unit_gap t (progression_gap_of_reports zero t one (le_refl one)
    (le_trans (Common.one_le_succ (num 99)) (le_add_left (num 100) t)) pN p2N rN r2N)

/-! ### The closed judgment -/

/-- The cutoff `n = t + 100` under the binder of `RiemannIPRA.RH`. -/
abbrev cutoff : PTm 1 := cutoffTm (var 0)

/-- The two range guards at degree one: `n > (500 · 2³)²` and `n > 361 · 2⁷ · (1 + blog (2n))⁴`,
written with the degree `0 + 1`. -/
abbrev unitGuards : Fm PTm 1 := rangeGuards zero (var 0)

/-- The context of a producer for `RiemannIPRA.RH`: the range guards at degree one. -/
abbrev unitContext : List (Fm PTm 1) := [unitGuards]

/-- **`RiemannIPRA.RH` from the column of the divisor one.** -/
theorem rh_of_unit_gap
    (h : unitContext ⊢[PRAAx]
      progressionFloorGap (precision zero (var 0)) cutoff one (floorAllowance zero (var 0))) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  .allI (excess_zero_of_unit_gap (Γ := []) (var 0) h)

/-- **`RiemannIPRA.RH` from the four reports at modulus one.** -/
theorem rh_of_unit_reports
    (pN : unitContext ⊢[PRAAx] computedPowerReport one cutoff cutoff)
    (p2N : unitContext ⊢[PRAAx] computedPowerReport one cutoff (two*cutoff))
    (rN : unitContext ⊢[PRAAx] remainingOutsideWideOrdinate cutoff cutoff one)
    (r2N : unitContext ⊢[PRAAx] remainingOutsideWideOrdinate cutoff (two*cutoff) one) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  .allI (excess_zero_of_unit_reports (Γ := []) (var 0) pN p2N rN r2N)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHEndpointUnit
