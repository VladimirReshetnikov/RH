import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerRootOrdinate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHRootGuardExclusion

/-! # `RiemannIPRA.RH` from the exclusion of high-ordinate crossed roots only

`RHRootGuardExclusion.rh_of_root_exclusion` derives `[] ⊢ RiemannIPRA.RH` from the two exclusions
`RootExclusion unitContext cutoff cutoff one` and `RootExclusion unitContext cutoff (two*cutoff) one`.
`OrdinaryPrimePowerRootOrdinate.crossed_root_ordinate_gt_sixteenth` proves, unconditionally in
iPRA, that every crossed root `r` in `rootContext Γ n₀ y one` (`100 ≤ n₀`) has `|Im r| > 1/16`,
i.e. `rawDen r < 16 · ad (imagPositive r) (imagNegative r)`.

This module adds that inequality to the context and reduces the milestone to the high-ordinate
case.

* `highRootContext Γ n₀ y q`: `rootContext Γ n₀ y q`, preceded by `rawDen r < 16 |Im r|`.
* `HighRootExclusion Γ n₀ y q`: `highRootContext Γ n₀ y q ⊢ ⊥`.

Proved (unconditionally in iPRA; each is the existence of an iPRA derivation):

* `rootExclusion_of_high`: `HighRootExclusion Γ n₀ y one → RootExclusion Γ n₀ y one` for
  `100 ≤ n₀` in `Γ`.
* `rh_of_high_root_exclusion`: `[] ⊢ RiemannIPRA.RH` from `HighRootExclusion` at the cutoffs
  `y = cutoff` and `y = two * cutoff` in `unitContext`.

Not proved: the two high-ordinate exclusions `HighRootExclusion unitContext cutoff cutoff one`
and `HighRootExclusion unitContext cutoff (two*cutoff) one`. These are now the only open
hypotheses of the ordinary RH milestone along this route. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianRationalL1 (rawDen)
open RetainedInteriorRootSquare (imagNegative imagPositive)
open RHEndpointUnit (cutoff unitContext)
open RHRootGuardExclusion (RootExclusion rootContext roots rh_of_root_exclusion)

variable {n : ℕ}

/-- The context of a crossed root of the principal split to the right of the cut whose
ordinate exceeds `1/16` in absolute value: `rawDen r < 16 · |Im r|` in front of
`rootContext Γ n₀ y q`. -/
def highRootContext (Γ : List (Fm PTm n)) (n₀ y q : PTm n) : List (Fm PTm (n+1)) :=
  let r : PTm (n+1) := entry (Syn.shift (roots n₀ y q)) (var 0)
  lt (rawDen r) (num 16 * ad (imagPositive r) (imagNegative r)) :: rootContext Γ n₀ y q

/-- **Exclusion of a high-ordinate crossed root (open).** A crossed root of the principal split
to the right of the cut with `|Im r| > 1/16` derives `⊥`. -/
def HighRootExclusion (Γ : List (Fm PTm n)) (n₀ y q : PTm n) : Prop :=
  highRootContext Γ n₀ y q ⊢[PRAAx] Fm.bot

/-- The low-ordinate case is excluded unconditionally, so the high-ordinate exclusion yields the
full root exclusion. -/
theorem rootExclusion_of_high {Γ : List (Fm PTm n)} (n₀ y : PTm n)
    (hn₀ : Γ ⊢[PRAAx] le (num 100) n₀) (excl : HighRootExclusion Γ n₀ y one) :
    RootExclusion Γ n₀ y one :=
  (Prf.impI excl).impE (crossed_root_ordinate_gt_sixteenth n₀ y hn₀)

/-- **`RiemannIPRA.RH` from the two high-ordinate exclusions at modulus one.** -/
theorem rh_of_high_root_exclusion
    (exclN : HighRootExclusion unitContext cutoff cutoff one)
    (excl2N : HighRootExclusion unitContext cutoff (two*cutoff) one) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_root_exclusion
    (rootExclusion_of_high cutoff cutoff (le_add_left (num 100) (var 0)) exclN)
    (rootExclusion_of_high cutoff (two*cutoff) (le_add_left (num 100) (var 0)) excl2N)

#print axioms rootExclusion_of_high
#print axioms rh_of_high_root_exclusion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
