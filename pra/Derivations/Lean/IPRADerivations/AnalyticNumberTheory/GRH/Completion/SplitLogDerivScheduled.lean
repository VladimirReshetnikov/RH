import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SplitLogDerivQuotient
import IPRADerivations.AnalyticNumberTheory.GRH.Evaluators.Principal.Taylor.PrincipalTaylorSplitValueError

/-!
# The scheduled tables: logarithmic derivative against the root sum of the split

The scheduled splits of the `L`-function tables pay their coefficient error on the disk of radius
`anchor J + 1` (centred variable): `E/K ≤ 1/2^(k+1)` for the stage `k` of the split
(`RetainedTaylorSplitValueError.scheduled_budget`, `PrincipalTaylorSplitValueError.split_budget`).
With `SplitLogDerivQuotient.split_log_derivative_disk` this gives, at a point `z` of the centred
variable with `|z| ≤ anchor J`, margin `|S(z)| ≥ 1/B`, slope `|S'(z)| ≤ M` and `2·B ≤ 2^(k+1)`:

    `|S'(z)/S(z) − Σ_i 1/(z − R_i)| ≤ (2·B + M·2·B·B)/2^(k+1)`,

where `R` is the full root list of the split of `S` (`length R = degree` entries, in the centred
variable; no remainder term).

* `budgeted_log_derivative`: this statement for any table whose split pays
  `errorNumerator S bound (ρ+1) · 2^p ≤ errorDenominator S bound t`, at `|z| ≤ ρ`, with `2^p` in
  place of `2^(k+1)`.
* `nonprincipal_log_derivative`: the table `NonprincipalExponentTaylorSplit.source` of the
  character with ordinal `b` modulo `q` at level `J`, stage `k + 1`, against
  `NonprincipalExponentTaylorSplit.roots`.
* `principal_log_derivative`: the table `PrincipalTaylorSplit.source q J (k+1)` against
  `PrincipalTaylorSplit.roots q J k`.

Not proved here (explicit hypotheses): the success tag of the split (`status = 1`), `q` positive
and `b < count q` (nonprincipal), the disk `|z| ≤ anchor J`, the margin `|S(z)| ≥ 1/B` and the
slope `|S'(z)| ≤ M` of the table at the point, and `2·B ≤ 2^(k+1)`. No margin of a table at a
point of the critical strip is derived in this module.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitLogDerivScheduled

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianCoefficientNameBounds (unit unit_positive bounded_radius_mono_one)
open GaussianRationalHorner (evaluate)
open GaussianRationalMetric (bounded distanceBounded)
open GaussianRationalLowerBounds (lower)
open GaussianRationalDistanceOrder (distance_congr distance_radius_mono)
open GaussianRationalQuotientPerturbation (quotient)
open GaussianRationalRootLogDerivative (rootSum)
open GaussianTaylorSplitCore (returnedPolynomial returnedRoots)
open GaussianTaylorSplitValueError (errorNumerator errorDenominator error_denominator_positive
  buffer_error)
open RetainedTaylorSplitDerivativeError (buffer_derivative_error)
open GeneratedExponentTables (block count)
open QuadraticTaylorSplit (horizon splitStage)
open QuarticTaylorCoefficientProgram (anchor)
open SplitLogDerivQuotient (split_log_derivative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- **A split that pays its coefficient error.** If the error of the split on the disk of radius
`ρ + 1` is at most `1/2^p`, then at `|z| ≤ ρ` with `|S(z)| ≥ 1/B`, `|S'(z)| ≤ M`, `2·B ≤ 2^p`, the
logarithmic derivative of the table is within `(2·B + M·2·B·B)/2^p` of the root sum of the
split. -/
theorem budgeted_log_derivative (S bound t z ρ p B M : PTm n)
    (hlen : Γ ⊢[PRAAx] length S ≐ succ bound)
    (hs : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S bound ≐ one)
    (budget : Γ ⊢[PRAAx] le (errorNumerator S bound (succ ρ)*unit p)
      (one*errorDenominator S bound t))
    (hz : Γ ⊢[PRAAx] bounded z ρ one) (hB : Γ ⊢[PRAAx] le one B)
    (margin : Γ ⊢[PRAAx] lower (evaluate S z) one B)
    (slope : Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate S z) M one)
    (small : Γ ⊢[PRAAx] le (two*B) (unit p)) :
    Γ ⊢[PRAAx] distanceBounded
      (quotient (GaussianRationalHornerDerivative.evaluate S z) (evaluate S z))
      (rootSum (returnedRoots S bound t) (length (returnedRoots S bound t)) z)
      (two*B+M*(two*B*B)) (unit p) := by
  have hden := error_denominator_positive (Γ := Γ) S bound t
  have hunit := unit_positive (Γ := Γ) p
  have value : Γ ⊢[PRAAx] distanceBounded (evaluate S z)
      (evaluate (returnedPolynomial S bound t) z) one (unit p) :=
    distance_radius_mono _ _ _ _ _ _ hden hunit budget
      (buffer_error S bound t z (succ ρ) hlen hs (Common.one_le_succ ρ)
        (bounded_radius_mono_one (le_succ_self ρ) hz))
  have slopeError : Γ ⊢[PRAAx] distanceBounded (GaussianRationalHornerDerivative.evaluate S z)
      (GaussianRationalHornerDerivative.evaluate (returnedPolynomial S bound t) z) one (unit p) :=
    distance_radius_mono _ _ _ _ _ _ hden hunit budget
      (buffer_derivative_error S bound t z ρ hlen hs hz)
  exact distance_congr (.eqRefl _) (.eqRefl _) (by ipra_ring) (.eqRefl _)
    (split_log_derivative S bound t z B M one (unit p) hs hB hunit value slopeError margin slope
      (le_congr (by ipra_ring) (.eqRefl _) small))

/-- **A nonprincipal table against its split.** For the character with ordinal `b` modulo `q`, the
table `S` at level `J` and stage `k + 1`, and the root list `R` of its split: at `|z| ≤ anchor J`
with `|S(z)| ≥ 1/B`, `|S'(z)| ≤ M` and `2·B ≤ 2^(k+1)`,
`|S'(z)/S(z) − Σ_i 1/(z − R_i)| ≤ (2·B + M·2·B·B)/2^(k+1)`. -/
theorem nonprincipal_log_derivative (q b J k z B M : PTm n)
    (hq : Γ ⊢[PRAAx] q ≐ succ (pred q)) (hb : Γ ⊢[PRAAx] lt b (count q))
    (hs : let T := entry (block q) b
      Γ ⊢[PRAAx] NonprincipalExponentTaylorSplit.status (sndT T) q (fstT T) J k ≐ one)
    (hz : Γ ⊢[PRAAx] bounded z (anchor J) one) (hB : Γ ⊢[PRAAx] le one B)
    (margin : let T := entry (block q) b
      Γ ⊢[PRAAx] lower
        (evaluate (NonprincipalExponentTaylorSplit.source (sndT T) q (fstT T) J (succ k)) z) one B)
    (slope : let T := entry (block q) b
      Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate
        (NonprincipalExponentTaylorSplit.source (sndT T) q (fstT T) J (succ k)) z) M one)
    (small : Γ ⊢[PRAAx] le (two*B) (unit (succ k))) :
    let T := entry (block q) b
    let S := NonprincipalExponentTaylorSplit.source (sndT T) q (fstT T) J (succ k)
    let R := NonprincipalExponentTaylorSplit.roots (sndT T) q (fstT T) J k
    Γ ⊢[PRAAx] distanceBounded
      (quotient (GaussianRationalHornerDerivative.evaluate S z) (evaluate S z))
      (rootSum R (length R) z) (two*B+M*(two*B*B)) (unit (succ k)) := by
  intro T S R
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S (horizon q J (succ k)) ≐ one :=
    (GaussianTaylorSplitCore.returned_status S (horizon q J (succ k)) (splitStage q J k)).eqSymm.eqTrans
      hs
  exact budgeted_log_derivative S (horizon q J (succ k)) (splitStage q J k) z (anchor J) (succ k) B M
    (NonprincipalExponentTaylorSplit.source_length _ _ _ _ _) htag
    (RetainedTaylorSplitValueError.scheduled_budget q b J k hq hb hs) hz hB margin slope small

/-- **The principal table against its split.** For the table `S = source q J (k+1)` and the root
list `R = roots q J k` of its split: at `|z| ≤ anchor J` with `|S(z)| ≥ 1/B`, `|S'(z)| ≤ M` and
`2·B ≤ 2^(k+1)`, `|S'(z)/S(z) − Σ_i 1/(z − R_i)| ≤ (2·B + M·2·B·B)/2^(k+1)`. -/
theorem principal_log_derivative (q J k z B M : PTm n)
    (hs : Γ ⊢[PRAAx] PrincipalTaylorSplit.status q J k ≐ one)
    (hz : Γ ⊢[PRAAx] bounded z (anchor J) one) (hB : Γ ⊢[PRAAx] le one B)
    (margin : Γ ⊢[PRAAx] lower (evaluate (PrincipalTaylorSplit.source q J (succ k)) z) one B)
    (slope : Γ ⊢[PRAAx] bounded (GaussianRationalHornerDerivative.evaluate
      (PrincipalTaylorSplit.source q J (succ k)) z) M one)
    (small : Γ ⊢[PRAAx] le (two*B) (unit (succ k))) :
    let S := PrincipalTaylorSplit.source q J (succ k)
    let R := PrincipalTaylorSplit.roots q J k
    Γ ⊢[PRAAx] distanceBounded
      (quotient (GaussianRationalHornerDerivative.evaluate S z) (evaluate S z))
      (rootSum R (length R) z) (two*B+M*(two*B*B)) (unit (succ k)) := by
  intro S R
  have htag : Γ ⊢[PRAAx] GaussianTaylorSplitCore.status S (horizon q J (succ k)) ≐ one :=
    (GaussianTaylorSplitCore.returned_status S (horizon q J (succ k)) (splitStage q J k)).eqSymm.eqTrans
      hs
  exact budgeted_log_derivative S (horizon q J (succ k)) (splitStage q J k) z (anchor J) (succ k) B M
    (PrincipalTaylorSplit.source_length _ _ _) htag
    (PrincipalTaylorSplitValueError.split_budget q J k hs) hz hB margin slope small

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SplitLogDerivScheduled
