import IPRADerivations.AnalyticNumberTheory.GRH.Completion.WeightedContourChartPrincipal
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerHighOrdinate

/-!
# The chart frontier is implied by the root exclusion

`WeightedContourChartPrincipal.rh_of_chart_frontier_principal` derives `[] ⊢ RiemannIPRA.RH` from
`ChartFrontierPrincipal`, and `RHRootGuardExclusion.rh_of_root_exclusion` derives it from the
exclusion of a crossed root to the right of the cut at the two cutoffs
(`RootExclusion unitContext cutoff y one`, `y = cutoff, 2·cutoff`). This module proves that the
frontier is **no stronger than the root exclusion**:

  `RootExclusion` at both cutoffs  ⟹  `ChartFrontierPrincipal`  ⟹  `[] ⊢ RiemannIPRA.RH`.

The frontier asks for derivations in the root context `unitRootContext y`; if that context derives
`⊥`, every conjunct is derivable for any choice of the parameters (`at_cutoffs_of_exclusion`).

* `at_cutoffs_of_exclusion`: every `AtCutoffs φ` from the two root exclusions;
* `principal_of_root_exclusion`: `ChartFrontierPrincipal` from the two root exclusions (all
  parameters `0`);
* `principal_of_high_root_exclusion`: the same from the two high-ordinate exclusions
  (`OrdinaryPrimeBands.HighRootExclusion`, crossed roots with `|Im r| > 1/16`), since the
  low-ordinate case is excluded unconditionally (`OrdinaryPrimeBands.rootExclusion_of_high`).

So no conjunct of the frontier (in particular the restriction of the right-side condition to crossed
entries, `WeightedContourCrossedRight`, and the fixed shapes of the chart chain) makes the chart route
harder than the root-exclusion interface. The converse (`ChartFrontierPrincipal` ⟹ the root
exclusions) holds pointwise inside the chain (`WeightedContourCrossedRight.rh_of_reference_contour_crossed`
derives each exclusion before calling `rh_of_root_exclusion`) but is not stated separately here.
Neither the frontier nor the exclusions are proved: they are the open, analytic content of RH on
this route.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartExclusion

open_ipra
open RHEndpointUnit (cutoff unitContext)
open RHRootGuardExclusion (RootExclusion)
open RHContour (AtCutoffs)
open OrdinaryPrimeBands (HighRootExclusion rootExclusion_of_high)
open WeightedContourChartPrincipal (ChartFrontierPrincipal)

/-- **Every formula at the cutoffs from the two root exclusions** (ex falso in the root context). -/
theorem at_cutoffs_of_exclusion
    (exclN : RootExclusion unitContext cutoff cutoff one)
    (excl2N : RootExclusion unitContext cutoff (two*cutoff) one) (φ : PTm 1 → Fm PTm 2) :
    AtCutoffs φ := fun y hy => by
  rcases hy with rfl | rfl
  · exact .botE _ exclN
  · exact .botE _ excl2N

/-- **`ChartFrontierPrincipal` from the two root exclusions.** All parameters are `0`. -/
theorem principal_of_root_exclusion
    (exclN : RootExclusion unitContext cutoff cutoff one)
    (excl2N : RootExclusion unitContext cutoff (two*cutoff) one) : ChartFrontierPrincipal :=
  have h := at_cutoffs_of_exclusion exclN excl2N
  ⟨fun _ => zero, fun _ => zero, fun _ => zero, fun _ => zero, fun _ => zero, fun _ => zero,
    fun _ => zero, fun _ => zero, fun _ => zero, fun _ => zero, fun _ => zero,
    h _, h _, h _, h _, h _, h _, h _, h _, h _, h _, h _, h _⟩

/-- **`ChartFrontierPrincipal` from the two high-ordinate root exclusions.** -/
theorem principal_of_high_root_exclusion
    (exclN : HighRootExclusion unitContext cutoff cutoff one)
    (excl2N : HighRootExclusion unitContext cutoff (two*cutoff) one) : ChartFrontierPrincipal :=
  principal_of_root_exclusion
    (rootExclusion_of_high cutoff cutoff (le_add_left (num 100) (var 0)) exclN)
    (rootExclusion_of_high cutoff (two*cutoff) (le_add_left (num 100) (var 0)) excl2N)

#print axioms at_cutoffs_of_exclusion
#print axioms principal_of_root_exclusion
#print axioms principal_of_high_root_exclusion

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.WeightedContourChartExclusion
