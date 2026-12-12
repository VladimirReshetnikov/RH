import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialApproximation
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialDiskFit
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourInitialQuery

/-! One signed polynomial approximates the regularized model throughout
the initial disk. All spectral clocks, root lists and panel counts are
chosen before quantifying over points in the disk. -/

set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 2600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialDisk

open_ipra
open LeanProofs.IPRA.Analysis
open FarRightSums (twistedRoots)
open GaussianCoefficientNameBounds (unit)
open PrimeRemainderDyadicLaplaceQuadrature (Grid)
open RHContourChartPoles (pole)
open RHContourInitialApproximation (signed opening compare)
open RHContourInitialBudget (cost input)
open RHContourInitialDiskFit (approximation)
open RHContourInitialQuery (read shared_long)
open RHContourMellinModel (normalizer regular)
open RHContourQuery (fixed atPoint base lift lifted)
open RHContourRealCentre (point direction)
open RHContourShareExtension (extend)
open SignedGammaWindowSelection.Grid (scalarAt subst_scalarAt)
open WeightedContourRH (chartOrigin)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def longGrid (q d b m extra L : PTm 1) : Grid :=
  let h := fixed q d b m extra
  let X := lift (unit L)
  extend h X (h.source.mesh*pw two (two*(two*X)))

theorem on_disk (g : Grid) (qF dF bF mF extraF LF r P WF EF DF RF : PTm 1)
    (x q d J k L m t l p C K κ A H F T n₀ e : PTm n) :
    let h := longGrid qF dF bF mF extraF LF
    let W := scalarAt WF x
    let E := scalarAt EF x
    let D := scalarAt DF x
    let R := scalarAt RF x
    (Γ ⊢[PRAAx] le one q) → (Γ ⊢[PRAAx] Primes.prime d) →
    (Γ ⊢[PRAAx] par d ≐ one) → (Γ ⊢[PRAAx] gcd q d ≐ one) →
    (Γ ⊢[PRAAx] input g h r (lift P) x (base x) q d J k L m t l p W C E D K κ A H R F) →
    (Γ ⊢[PRAAx] opening q d J t l m W E D κ F T) →
    (Γ ⊢[PRAAx] le (cost q d J A H T F*unit e) (unit m)) →
    (Γ ⊢[PRAAx] approximation (signed g h r x k m K κ n₀) K (pole J C E) (normalizer q)
      (chartOrigin J) (regular q J t l) (twistedRoots q d J t) (point J W E D zero)
      (direction W E D) e) := by
  intro h W E D R hq hd odd cop ready model paid
  change Γ ⊢[PRAAx] SegmentPositivityTwisted.coprimeTo q d at cop
  unfold approximation
  ipra_enter [hv] with [hq,hd,odd,cop,ready,model,paid]
    using [W,E,D,R,pole,direction,AnalyticNumberTheory.Fermat.subst_prime,par,subst_scalarAt,
      SegmentPositivityTwisted.subst_coprimeTo,SegmentPositivityTwisted.subst_twistedRoots]
  ipra_scope v sh Δ shifting [x]
  have obs : Δ ⊢[PRAAx] scalarAt (lift P) (base x') ≐ scalarAt (lift P) (atPoint x' v zero) :=
    (lifted P x' zero zero).eqTrans (lifted P x' v zero).eqSymm
  exact RHContourInitialApproximation.compare g h r (lift P) _ _ _ _
    x' (base x') (atPoint x' v zero) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ v
    hq hd odd cop ready model paid hv (shared_long qF dF bF mF extraF LF x' v) obs
    (read WF EF DF RF x' v)

#print axioms on_disk

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourInitialDisk
