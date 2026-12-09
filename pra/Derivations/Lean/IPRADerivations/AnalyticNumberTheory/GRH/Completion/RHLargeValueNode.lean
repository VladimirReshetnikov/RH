import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHLargeValueSearch
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHSourceFloorExclusion
import IPRADerivations.AnalyticNumberTheory.GRH.Disk.Principal.CountedDiskPrincipalPhysicalBudget
import IPRADerivations.Analysis.RationalArithmetic.Complex.GaussianFieldTactics
import IPRADerivations.Foundations.PowerTactics

/-!
# The large logarithmic derivative at the nodes of the remaining region

`RHSourceFloorExclusion.exclusionContext Γ N y 1` is the context of a node of the remaining region
at which the source floor fails (the failed floor, the eight formulas of the region, the node
context of the principal scan); `RiemannIPRA.RH` follows from `⊥` in that context at the two
cutoffs (`RHSourceFloorExclusion.rh_of_exclusion`).

This module derives, in that context, the conclusion of the large-value search
(`RHLargeValueSearch.largeValueAt`) with the fixed threshold `τ = 197`: with `P` the stored table
of `(s - 1) ζ(s)`, `m = 1 + it` the margin point of the node `z`, and `E₀` the denominator of the
floor at `m`, there is an index `i < N` such that the point `w = m + (i/N)(z - m)` of the horizontal
segment from `m` to `z` satisfies

    |P(w)| ≥ 3/(E₀·2^985),    |P'(w)/P(w)| ≥ 40·197/24 = 985/3,    |w - m| ≤ 1/2.

* `large_value_of_guards`: for the report parameters `J = reportJT 1 y`, `L = reportLT N` and
  arbitrary terms `S H i j u` in an arbitrary context: an eligible node
  (`PrincipalSourceFloorNode.Eligible`), the eight formulas of the remaining region and the failed
  floor give `largeValueAt 1 J L S H j u 197`. The stage payment is
  `CountedDiskPrincipalPhysicalBudget.center_payment`, the abscissa bounds `1/2 ≤ Re s < 1` are the
  first two formulas of the region, and the room `E₀·2^985 < 2^(μ+2)` is
  `RHLargeValueSearch.room_fixed`.
* `large_value_at_node`: `exclusionContext Γ N y 1 ⊢ largeValueNode N y` for `Γ ⊢ 100 ≤ N`
  (eligibility is `PrincipalSourceFloorEligible.eligible_at_node`).
* `exclusion_of_refutation`, `rh_of_refutation`: hence a refutation of the large value at the nodes
  of the remaining region gives the exclusion of the failed floor, and at the two cutoffs
  `[] ⊢ RiemannIPRA.RH`.

Not proved here: the refutation of the large value (hypotheses `refN`, `ref2N` of
`rh_of_refutation`, `refute` of `exclusion_of_refutation`). The statement to refute is one large
value of `|P'/P|` at one point of a horizontal segment of length at most `1/2` ending on the line
one, together with the lower bound of `|P|` there; nothing in this module bounds `P'/P` from above.
-/

set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLargeValueNode

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open CompletionPointwise (principalNodeContext)
open CountedDiskPrincipalBoundaryCoordinates (realNumerator)
open CountedDiskPrincipalClearanceGrid (mesh)
open CountedDiskPrincipalPhysicalBudget (center_payment)
open CountedDiskPrincipalPhysicalOrdinate (stripDenominator)
open CountedDiskPrincipalSourceClearance (clearanceDenominator)
open CountedDiskPrincipalSplitChart (reportSplitStage)
open CountedDiskPrincipalTaylorChart (vertexCenter)
open CountedDiskRetainedTaylorChart (chartPoint)
open CountedGridResolutionTerm (resolutionT)
open GaussianRationalL1 (rawDen)
open GaussianRationalSquareGrid (grid)
open OneSidedReportScaleTerms (reportJT reportLT subst_reportJT subst_reportLT)
open PrincipalRightGridFormula (denominatorT)
open PrincipalSourceFloorEligible (eligible_at_node)
open PrincipalSourceFloorNode (Eligible)
open QuarticTaylorCoefficientProgram (anchor)
open RHEndpoint (cutoff_ge)
open RHEndpointUnit (cutoff unitContext)
open RHSourceFloorExclusion (exclusionContext SourceFloorExclusion shift_lift_one rh_of_exclusion)
open RHSourceFloorRegion (failedFloorAt remainingGuards half_of_active real_lt_of_strip)
open RightGridVertexMargin (liftGrid)
open RHLargeValueSearch (largeValueAt failed_floor_large room_fixed)

/-! ### An eligible node of the remaining region -/

/-- **The large value at an eligible node of the remaining region**, for the report parameters. -/
theorem large_value_of_guards {k : ℕ} {Δ : List (Fm PTm (k+1))} (y N S H i j u : PTm (k+1))
    (e : Eligible Δ one (reportJT one y) (reportLT N) S H i j u)
    (guards : ∀ φ ∈ remainingGuards one (reportJT one y) (reportLT N) S H j u, Δ ⊢[PRAAx] φ)
    (failed : Δ ⊢[PRAAx] failedFloorAt one (reportJT one y) (reportLT N) S H j u) :
    Δ ⊢[PRAAx] largeValueAt one (reportJT one y) (reportLT N) S H j u (num 197) := by
  let J := reportJT one y
  let L := reportLT N
  let z := chartPoint (vertexCenter J S H j) u
  let a := realNumerator (anchor J) z
  let b := rawDen z
  have pay := center_payment one y N H (le_refl one) e.hH
  have hL1 : Δ ⊢[PRAAx] le one L := le_trans (Common.one_le_succ (num 7)) e.hL
  have r1 : Δ ⊢[PRAAx] le ((num 512*L+num 33)*b) ((num 1024*L)*a) := guards _ (List.Mem.head _)
  have r2 : Δ ⊢[PRAAx] lt (stripDenominator one J H*a+b) (stripDenominator one J H*b) :=
    guards _ (List.Mem.tail _ (List.Mem.head _))
  have hab : Δ ⊢[PRAAx] le a b := le_of_lt (real_lt_of_strip _ a b r2)
  have hhalf : Δ ⊢[PRAAx] le b (two*a) := half_of_active L a b hL1 r1
  exact failed_floor_large one J L S H j u (num 197) (le_refl one) e.hL e.hS e.hH e.hj e.hu
    (Common.one_le_succ (num 196)) pay hhalf hab failed (room_fixed J L H pay)

/-! ### The nodes of the exclusion context -/

section Node

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem lift_J (y : PTm n) :
    Syn.shift (liftGrid (reportJT one y)) = reportJT one (Syn.shift (liftGrid y)) := by
  have h : Syn.shift (liftGrid (reportJT (one : PTm n) y)) =
      reportJT (Syn.shift (liftGrid one)) (Syn.shift (liftGrid y)) := by
    simp only [liftGrid, Syn.shift, subst_reportJT]
  rw [h, shift_lift_one]

theorem lift_L (N : PTm n) :
    Syn.shift (liftGrid (reportLT N)) = reportLT (Syn.shift (liftGrid N)) := by
  simp only [liftGrid, Syn.shift, subst_reportLT]

/-- The large value at the node of the exclusion context, at the terms that the node test reads,
with the threshold `τ = 197`. -/
def largeValueNode (N y : PTm n) : Fm PTm (n+3) :=
  let J := reportJT (one : PTm n) y
  let L := reportLT N
  let q' := liftGrid (one : PTm n)
  let J' := liftGrid J
  let L' := liftGrid L
  let H' := J'+num 8
  let S := denominatorT q' L' H' (resolutionT q' L' H')
  let s (v : PTm (n+2)) := Syn.shift v
  let M := mesh q' J' (succ (reportSplitStage q' J' L')) (clearanceDenominator q' J' L')
  let u := entry (grid one (s M)) (var 0)
  largeValueAt one (s J') (s L') (s S) (s H') (s (var 0)) u (num 197)

/-- **The large value at every node of the remaining region where the floor fails.** -/
theorem large_value_at_node (N y : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N) :
    exclusionContext Γ N y one ⊢[PRAAx] largeValueNode N y := by
  have e := eligible_at_node (Γ := Γ) N y one (le_refl one) hN
  unfold exclusionContext largeValueNode
  dsimp only at e ⊢
  rw [shift_lift_one] at e ⊢
  rw [lift_J, lift_L] at e ⊢
  exact large_value_of_guards _ _ _ _ _ _ _
    (e.weaken (fun φ hφ => List.mem_cons_of_mem _ (List.mem_append_right _ hφ)))
    (fun φ hφ => .hyp (List.mem_cons_of_mem _ (List.mem_append_left _ hφ))) Prf.hyp0

/-- **The exclusion from a refutation of the large value.** -/
theorem exclusion_of_refutation (N y : PTm n) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (refute : (largeValueNode N y :: exclusionContext Γ N y one) ⊢[PRAAx] Fm.bot) :
    SourceFloorExclusion Γ N y :=
  (Prf.impI refute).impE (large_value_at_node N y hN)

end Node

/-- **`RiemannIPRA.RH` from the refutation of the large value at the two cutoffs.** -/
theorem rh_of_refutation
    (refN : (largeValueNode cutoff cutoff :: exclusionContext unitContext cutoff cutoff one)
      ⊢[PRAAx] Fm.bot)
    (ref2N : (largeValueNode cutoff (two*cutoff) ::
      exclusionContext unitContext cutoff (two*cutoff) one) ⊢[PRAAx] Fm.bot) :
    ([] : List (Fm PTm 0)) ⊢[PRAAx] Riemann.RiemannIPRA.RH :=
  rh_of_exclusion (exclusion_of_refutation cutoff cutoff cutoff_ge refN)
    (exclusion_of_refutation cutoff (two*cutoff) cutoff_ge ref2N)

#print axioms large_value_of_guards
#print axioms large_value_at_node
#print axioms rh_of_refutation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHLargeValueNode
