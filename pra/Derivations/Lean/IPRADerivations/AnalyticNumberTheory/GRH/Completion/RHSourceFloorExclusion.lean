import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHSourceFloorRegion
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHSourceFloorActive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHEndpoint

/-!
# `RiemannIPRA.RH` from the exclusion of a failed source floor in the remaining region

`RHEndpoint.rh_of_source_floors` derives `[] ⊢ RiemannIPRA.RH` from the two source floors
`SourceNodeFloor unitContext n n 1` and `SourceNodeFloor unitContext n (2n) 1` (`n = t + 100`).
A source floor is the bound `|P(z)| ≥ 3/2^(μ+2)` for the stored Taylor table `P` of `(s − 1) ζ(s)`
at every node of the report scan, under the thirteen paid guards. This module replaces each floor
by the statement that a zero-exclusion argument delivers: a FAILED floor at a node of the
remaining region is contradictory.

Notation (modulus `q = 1`, `y ∈ {n, 2n}`): `J = reportJT 1 y`, `L = reportLT n`, `H = J + 8`,
`S` the grid denominator, `P = source 1 J (reportSplitStage 1 J L + 1)`, `μ = meshExponent 1 J L`;
a node is a column `i`, a row `j` and an index `k` of the signed chart list, `u` the `k`-th sample,
`z = c_j + (15/8) u` its chart point, and `s = a/b + i t` the point that `z` represents.

* `exclusionContext Γ N y q` is the context of a node of the remaining region where the floor
  fails: the failed floor `|P(z)| < 3/2^(μ+2)` (`RHSourceFloorRegion.failedFloorAt`), the eight
  formulas `RHSourceFloorRegion.remainingGuards`, and the node context
  `CompletionPointwise.principalNodeContext Γ N y q` (the column `first ≤ i < 2S`, the row
  `j ≤ 2HS`, `u` a listed sample in the unit disk within `(M+B)/(BM)` of the vertex query).
  At `q = 1` the eight formulas say
    `1/2 + 33/(1024 L) ≤ Re s < 1 − 1/D`  (`D = stripDenominator 1 J H`),
    `|t| > 1/W₀` and `|t| > 1/W_J`        (`W₀ = 16 (1 + valueCap 1 0)`, `W_J = 128 (1 + valueCap 1 J)`),
    `s` outside the paid disk about `1 + i t_j` of the row (`CountedDiskPrincipalOrdinateBand`),
    `|s − 1| > 1/(8 (1 + valueCap 1 J))` and `|s − 1| > 1/(8 (1 + lip))` (the two pole disks),
    `|s − (2 + i t_j)| > 1/(16 (1 + lip))` (the edge disk; implied by `Re s < 1`).
* `SourceFloorExclusion Γ N y` (the named hypothesis): `exclusionContext Γ N y 1 ⊢ ⊥`.

Proved:

* `source_floor_of_exclusion`: for `Γ ⊢ 100 ≤ N`, `SourceFloorExclusion Γ N y` gives
  `SourceNodeFloor Γ N y 1`. The floor comparison is one order comparison of naturals, so
  "failed or held" is derivable (`RHSourceFloorRegion.failed_or_floor`); the eight formulas are
  derived from the thirteen paid guards and the node context
  (`RHSourceFloorRegion.remaining_of_paid`, `RHSourceFloorActive.active_at_node`).
* `exclusion_of_source_floor`: the converse, so the exclusion is equivalent to the floor and the
  reduction loses nothing.
* `rh_of_exclusion`: `[] ⊢ RiemannIPRA.RH` from `SourceFloorExclusion unitContext n n` and
  `SourceFloorExclusion unitContext n (2n)`.

Not proved: the two exclusions `SourceFloorExclusion unitContext cutoff cutoff` and
`SourceFloorExclusion unitContext cutoff (two*cutoff)`. They are the hypotheses `exclN`, `excl2N`
of `rh_of_exclusion`, and its only hypotheses.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHSourceFloorExclusion

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CompletionPointwise (principalNodeContext principalNodeTest)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedGridResolutionTerm (resolutionT)
open GaussianRationalSquareGrid (grid)
open OneSidedReportScaleTerms (reportJT reportLT)
open PrincipalRightGridFormula (denominatorT)
open PrincipalSourceFloor (SourceNodeFloor sourceNodeContext)
open PrincipalSourceFloorEligible (eligible_at_node)
open RHEndpoint (rh_of_source_floors cutoff_ge)
open RHEndpointUnit (cutoff unitContext)
open RHSourceFloorActive (active_at_node)
open RHSourceFloorRegion (failedFloorAt remainingGuards floor_of_exclusion exclusion_of_floor)
open RightGridVertexMargin (liftGrid)

variable {n : ℕ}

/-- The modulus `1` under the three binders of the node scan is the term `1`. -/
theorem shift_lift_one : Syn.shift (liftGrid (one : PTm n)) = (one : PTm (n+3)) := by
  simp only [liftGrid, Syn.shift, one, PTm.subst_succ, PTm.subst_zero]

/-- The context of a node of the remaining region at which the source floor fails: the failed
floor, the eight formulas of the remaining region, and the node context of the principal scan, at
the terms that the node test reads. -/
def exclusionContext (Γ : List (Fm PTm n)) (N y q : PTm n) : List (Fm PTm (n+3)) :=
  let J := reportJT q y
  let L := reportLT N
  let q' := liftGrid q
  let J' := liftGrid J
  let L' := liftGrid L
  let H' := J'+num 8
  let S := denominatorT q' L' H' (resolutionT q' L' H')
  let s (v : PTm (n+2)) := Syn.shift v
  let M := mesh q' J' (succ (reportSplitStage q' J' L')) (clearanceDenominator q' J' L')
  let u := entry (grid one (s M)) (var 0)
  failedFloorAt (s q') (s J') (s L') (s S) (s H') (s (var 0)) u ::
    (remainingGuards (s q') (s J') (s L') (s S) (s H') (s (var 0)) u ++
      principalNodeContext Γ N y q)

/-- **Exclusion of a failed source floor (open).** At the modulus `1`: at every node of the
remaining region, the failed floor `|P(z)| < 3/2^(μ+2)` derives `⊥`. The column, the row and the
list index are free object variables; `N`, `y` are arbitrary terms over the context `Γ`. -/
def SourceFloorExclusion (Γ : List (Fm PTm n)) (N y : PTm n) : Prop :=
  exclusionContext Γ N y one ⊢[PRAAx] Fm.bot

/-- **The source floor from the exclusion of its failure.** -/
theorem source_floor_of_exclusion {Γ : List (Fm PTm n)} (N y : PTm n)
    (hN : Γ ⊢[PRAAx] le (num 100) N) (excl : SourceFloorExclusion Γ N y) :
    SourceNodeFloor Γ N y one := by
  have e := eligible_at_node (Γ := Γ) N y one (le_refl one) hN
  have hL := le_trans (Common.one_le_succ (num 7)) e.hL
  have act := active_at_node (Γ := Γ) N y one (le_refl one) hN
  unfold SourceFloorExclusion exclusionContext at excl
  unfold SourceNodeFloor sourceNodeContext principalNodeTest
  dsimp only at act excl ⊢
  rw [shift_lift_one] at excl ⊢
  exact floor_of_exclusion _ _ _ _ _ _ hL act excl

/-- **The exclusion from the source floor.** The converse of `source_floor_of_exclusion`. -/
theorem exclusion_of_source_floor {Γ : List (Fm PTm n)} (N y : PTm n)
    (floor : SourceNodeFloor Γ N y one) : SourceFloorExclusion Γ N y := by
  unfold SourceNodeFloor sourceNodeContext principalNodeTest at floor
  unfold SourceFloorExclusion exclusionContext
  dsimp only at floor ⊢
  rw [shift_lift_one] at floor ⊢
  exact exclusion_of_floor _ _ _ _ _ _ floor

/-- **`RiemannIPRA.RH` from the two exclusions at modulus one.** If, at the cutoffs `n` and `2n`,
a failed source floor at a node of the remaining region derives `⊥`, then `[] ⊢ RiemannIPRA.RH`. -/
theorem rh_of_exclusion
    (exclN : SourceFloorExclusion unitContext cutoff cutoff)
    (excl2N : SourceFloorExclusion unitContext cutoff (two*cutoff)) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_source_floors
    (source_floor_of_exclusion cutoff cutoff cutoff_ge exclN)
    (source_floor_of_exclusion cutoff (two*cutoff) cutoff_ge excl2N)

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHSourceFloorExclusion
