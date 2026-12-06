import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimePaidLiteralWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.CenteredGeometricPrimeUniformSource
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairScale

/-! Read the original chosen chart and unsigned source bound
at the least paid signed moment allowance. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeChosenMoments

open_ipra
open LeanProofs.IPRA.Analysis.Products (fact)
open CenteredGeometricPrimeLiteralDirections (literalError)
open CenteredGeometricPrimeLiteralRows (projectedLiteralRows)
open CenteredGeometricPrimeModel (sourceDenominator)
open CenteredGeometricPrimeModelGuard (scaledNormalizer)
open CenteredGeometricPrimeMoment (Data positiveMoment negativeMoment)
open CenteredGeometricPrimePaidLiteralWindow (paid_literal_moments)
open CenteredGeometricPrimePhysicalWindow (linearMassCap)
open CenteredGeometricPrimeSource (sourcePos sourceNeg)
open CenteredGeometricPrimeUniformSource (linear_rows_at_chosen_center)
open PrimeRemainderCenterName (source)
open PrimeRemainderChosenMeshChart (centerClock chart chart_length uniform_leading_bound)
open PrimeRemainderCorrectedLeadingBound (chartLeadingCap)
open PrimeRemainderFineMeshRadius (coarseFloor)
open PrimeRemainderGeometricHinge (lastCutoff)
open PrimeRemainderOriginalCenter (withOriginalCenter)
open PrimeRemainderPairFineClock (chosenRowError)
open PrimeRemainderPairScale (leadingCost)
open PrimeRemainderUniformCenterCap (cap)
open SignedGammaComputedMesh (meshPairAt)
open SignedGammaCubicWindowPayment (leastAllowance)
open SignedGammaGeometricWeights (centralScale)
open SignedGammaPhysicalWindowClock (splitCost)
open SignedGammaSharpPhysicalStep (fineFloor)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- The chosen chart's literal rows give both signed moment
directions and the unit window mass allowance. -/
theorem chosen_moments (data : Data) (s J : PTm 1) (x Q l T : PTm n)
    (hSrc : Γ ⊢[PRAAx] source (scalarAt data.arithmetic.modulus x) (scalarAt data.arithmetic.twist x))
    (ha : Γ ⊢[PRAAx] le one (scalarAt data.grid.scale x))
    (hS : Γ ⊢[PRAAx] le one (scalarAt data.grid.denominator x))
    (hQ : Γ ⊢[PRAAx] le one Q) :
    let f := withOriginalCenter data s J
    let q := scalarAt data.arithmetic.modulus x
    let d := scalarAt data.arithmetic.twist x
    let j := scalarAt J x
    let a := scalarAt data.grid.scale x
    let K := scalarAt data.grid.order x
    let S := scalarAt data.grid.denominator x
    let A := pw a (num 3)
    let N := scalarAt data.horizon x
    let M := scalarAt data.arithmetic.mesh x
    let L := scalarAt data.arithmetic.horizon x
    let Z := scalarAt (lastCutoff data.grid data.horizon) x
    let W := cap q d j
    let E := chosenRowError q d j A K
    let P := chart q d j a one Q K
    let F := fact K*chartLeadingCap q d j K
    let er := literalError a K T E (linearMassCap A T W)
    let B := leastAllowance f x er Q F one
    let v := meshPairAt f.grid f.horizon (sourcePos f) (sourceNeg f) x Q l
    scalarAt s x = centerClock q j a Q K →
    (Γ ⊢[PRAAx] le one M) →
    (Γ ⊢[PRAAx] le (M*succ S) L) →
    (Γ ⊢[PRAAx] le (M*Z) L) →
    (Γ ⊢[PRAAx] le (M*pw two (two*(two*Z))) L) →
    (Γ ⊢[PRAAx] le N (S*T)) →
    (Γ ⊢[PRAAx] le (coarseFloor q d j one) A) →
    (Γ ⊢[PRAAx] le (leadingCost q d j K) a) →
    (Γ ⊢[PRAAx] le (fineFloor a T) Q) →
    (Γ ⊢[PRAAx] le (splitCost K er) Q) →
    (Γ ⊢[PRAAx] projectedLiteralRows f v (scaledNormalizer f x) P Q E (pw Q (succ K))) →
    (Γ ⊢[PRAAx] le (positiveMoment f x) (negativeMoment f x+B) ⋏
      le (negativeMoment f x) (positiveMoment f x+B) ⋏
      le B (centralScale S N K*(sourceDenominator f x*one))) := by
  intro f q d j a K S A N M L Z W E P F er B v readS hM hSlope hZ hCheb hCut hc hLead hFine hPay rows
  have growth := linear_rows_at_chosen_center data s J x Q hSrc ha hQ hS readS hM hSlope hZ hCheb
  have leading := uniform_leading_bound q d j a one Q K hSrc ha hc
  exact paid_literal_moments f x Q l P T E W F one hS ha hSrc.andE₁ hQ (le_refl one) hCut
    hFine hLead hPay (chart_length q d j a one Q K) leading growth rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.CenteredGeometricPrimeChosenMoments
