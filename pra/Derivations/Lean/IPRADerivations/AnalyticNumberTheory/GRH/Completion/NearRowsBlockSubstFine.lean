import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderPairedSourceConfiguration
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartProgramReadback
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Windows.PrimeRemainderChartRadiusReadback

/-!
# Substitution lemmas for the fine stage of the source configuration

The scalar programs of `PrimeRemainderPairedSourceConfiguration.originalSource` are built from the
programs of its inputs by term-level functions `f : PTm n → … → PTm n`, defined uniformly in the
number `n` of variables. Such a function commutes with substitution,

  `(f a b)[σ] = f a[σ] b[σ]`,

an equality of terms. The equation is what makes `f` available to the term congruence of the
calculus: `Prf.eqCongr` applied to `f (var 0) (var 1)` gives `Γ ⊢ f a b ≐ f a' b'` from
`Γ ⊢ a ≐ a'` and `Γ ⊢ b ≐ b'` (see `NearRowsBlockAgree`).

This module proves the equation for the functions of the fine denominator that had no public
substitution lemma:

* `subst_order`: the order `15 + (b + 1)` of the common grid;
* `subst_pairFineExtra`, `subst_cutoffDemand`;
* `subst_paidFineIndex`, `subst_scanCoefficient`: the two parts of `fineIndex`;
* `subst_chartCutoffExponent`, `subst_cutoffCoefficient`: the polynomial envelope of the chart
  cutoff;
* `subst_chosenRowError`: the chosen-vertex error.

`scanCoefficient` and `cutoffCoefficient` are defined through private auxiliary terms of their
modules; the proofs restate their bodies. `subst_pairFineDenominator` itself is in
`NearRowsBlockSubstStages`.

All statements are equalities of terms. There are no derivations and no hypotheses.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsBlockSubstFine

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit subst_unit)
open GaussianRootSchedule (binaryLength subst_binaryLength)
open GeneratedExponentTables (count)
open PrimeRemainderChartCutoffGrowth (chartCutoff cutoffCoefficient cutoffExponent)
open PrimeRemainderChartProgramReadback (subst_chartCutoff subst_uniformCenterCap)
open PrimeRemainderChartRadiusReadback (subst_fineFloor)
open PrimeRemainderDyadicScanClock (fineIndex scanCoefficient)
open PrimeRemainderFixedGapCutoffGrowth (degree)
open PrimeRemainderPairFineClock (chosenRowError cutoffDemand pairFineDenominator)
open PrimeRemainderPairScale (pairFineExtra)
open PrimeRemainderSignedLocalMean (tailCost retainedTailCost principalTailCost)
open PrimeRemainderUniformCenterCap (cap)
open PrimeRemainderVariableFiniteEulerMesh (finiteCutoff)
open PrimeRemainderVariableFiniteEulerName (columnQuadraticCoefficient)
open PrincipalRightVaryingMomentName (subst_momentCutoff)
open RetainedVaryingEulerLogRecurrence (subst_namedCutoff)
open SignedGammaDyadicFineClock (dominatingIndex paidFineIndex)
open SignedGammaMomentBudget (order)

variable {n m : ℕ}

theorem subst_order (σ : Fin n → PTm m) (b : PTm n) :
    Syn.subst σ (order b) = order (Syn.subst σ b) := by
  simp [order, PTm.subst_num]

theorem subst_pairFineExtra (σ : Fin n → PTm m) (q r d J a K : PTm n) :
    Syn.subst σ (pairFineExtra q r d J a K) =
      pairFineExtra (Syn.subst σ q) (Syn.subst σ r) (Syn.subst σ d) (Syn.subst σ J)
        (Syn.subst σ a) (Syn.subst σ K) := by
  simp [pairFineExtra, subst_fineFloor, PTm.subst_num]

theorem subst_cutoffDemand (σ : Fin n → PTm m) (q r a Q K ext : PTm n) :
    Syn.subst σ (cutoffDemand q r a Q K ext) =
      cutoffDemand (Syn.subst σ q) (Syn.subst σ r) (Syn.subst σ a) (Syn.subst σ Q)
        (Syn.subst σ K) (Syn.subst σ ext) := by
  simp [cutoffDemand, subst_chartCutoff]

theorem subst_paidFineIndex (σ : Fin n → PTm m) (a K L E C extra : PTm n) :
    Syn.subst σ (paidFineIndex a K L E C extra) =
      paidFineIndex (Syn.subst σ a) (Syn.subst σ K) (Syn.subst σ L) (Syn.subst σ E)
        (Syn.subst σ C) (Syn.subst σ extra) := by
  simp [paidFineIndex, dominatingIndex, SignedGammaSharpPhysicalStep.fineFloor,
    SignedGammaPhysicalWindowClock.splitCost, CenteredGeometricPrimeLiteralDirections.literalError,
    CenteredGeometricPrimePhysicalWindow.linearMassCap, SignedGammaNormalizedErrorPayment.kernelCost,
    PTm.subst_num]

theorem subst_scanCoefficient (σ : Fin n → PTm m) (A K W B e : PTm n) :
    Syn.subst σ (scanCoefficient A K W B e) =
      scanCoefficient (Syn.subst σ A) (Syn.subst σ K) (Syn.subst σ W) (Syn.subst σ B)
        (Syn.subst σ e) := by
  let body {k : ℕ} (A K W B e : PTm k) : PTm k :=
    succ (two*((num 2+binaryLength A+binaryLength (num 40*succ A)+
      binaryLength (W*A+num 4*A*A+B))+(succ K+(succ K+e))))
  change Syn.subst σ (body A K W B e) =
    body (Syn.subst σ A) (Syn.subst σ K) (Syn.subst σ W) (Syn.subst σ B) (Syn.subst σ e)
  simp [body, subst_binaryLength, PTm.subst_num]

theorem subst_chartCutoffExponent (σ : Fin n → PTm m) (a K : PTm n) :
    Syn.subst σ (cutoffExponent a K) = cutoffExponent (Syn.subst σ a) (Syn.subst σ K) := by
  simp [cutoffExponent, degree, PTm.subst_num]

theorem subst_chosenRowError (σ : Fin n → PTm m) (q d J A K : PTm n) :
    Syn.subst σ (chosenRowError q d J A K) =
      chosenRowError (Syn.subst σ q) (Syn.subst σ d) (Syn.subst σ J) (Syn.subst σ A)
        (Syn.subst σ K) := by
  simp [chosenRowError, subst_uniformCenterCap, tailCost, retainedTailCost, principalTailCost,
    PrimeRemainderPhysicalLocalTail.fineTailCap, PrimeRemainderLocalQuotientTail.localTailCap,
    PrimeRemainderComputedQuotientTail.tailCap, PrimeRemainderComputedQuotientTail.tableCap,
    PrimeRemainderPoleDerivativeChart.retainedPairCap,
    PrimeRemainderPoleDerivativeChart.principalPairCap,
    PrimeRemainderOriginalChartNormalization.retainedCap,
    PrimeRemainderOriginalChartNormalization.principalCap, RetainedAxisCenter.centerDenominator,
    RetainedNonrealAxisCenter.shift, RetainedTaylorDegreeBudget.magnitude,
    RetainedTaylorDegreeBudget.outerNumerator, RetainedTaylorDegreeBudget.innerNumerator,
    PrincipalTaylorUniformCoefficientBound.sourceCoefficientCap,
    PrincipalRightUniformDerivative.outerNumerator, PrincipalRightUniformDerivative.innerNumerator,
    PTm.subst_num]

theorem subst_cutoffCoefficient (σ : Fin n → PTm m) (q a : PTm n) :
    Syn.subst σ (cutoffCoefficient q a) = cutoffCoefficient (Syn.subst σ q) (Syn.subst σ a) := by
  let body {k : ℕ} (q a : PTm k) : PTm k :=
    finiteCutoff zero (pw a (num 3))*
      pw ((num 8*unit (binaryLength (pw a (num 3))))*
        unit (binaryLength (succ (count q)*columnQuadraticCoefficient (pw a (num 3))))*
          ((num 768*pw a (num 3))*(num 768*pw a (num 3)))) (degree (pw a (num 3)))
  change Syn.subst σ (body q a) = body (Syn.subst σ q) (Syn.subst σ a)
  simp [body, finiteCutoff, subst_namedCutoff, subst_momentCutoff, degree,
    columnQuadraticCoefficient, subst_binaryLength, subst_unit, PTm.subst_num]

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.NearRowsBlockSubstFine
