import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadClassBound
import IPRADerivations.AnalyticNumberTheory.ModularArithmetic.MatrixTuples.SpreadSingularCounts
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadSplitAction
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Cancellation.GaussianCancellationBound

/-! From bounds for the admissible bases to an estimate on the conjugacy average. -/

set_option autoImplicit false
set_option maxHeartbeats 440000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit

open_ipra exports
open SpreadSingular
open LeanProofs.IPRA.Analysis.GaussianRationalPermutationSum
  (contract subst_contract boundedRange inverseLaw subst_boundedRange subst_inverseLaw)
open SpreadDualVolume (dimension support)
open LeanProofs.IPRA.Analysis
open GaussianRationalFiniteSum (sum_canonical)
open GaussianRationalHorner (qmul)
open GaussianRationalNaturalScale (naturalPoint)
open GaussianRationalMetric (qsub)
open GaussianPositiveRealArithmetic (positive)
open GaussianRationalRiemannRefinement (weight)
open SpreadClassPairing (meanEnergy)
open SpreadClassMass (price correlations)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem correlation_formula (Y : PTm 2) (p N s y : PTm n) (f : Γ ⊢[PRAAx] field p N) :
    let G := survivors p N s
    let x := parameters p N s
    Γ ⊢[PRAAx] meanEnergy Y conjugate G G x y ≐ qmul (weight one one G) (correlations Y conjugate G G x y) :=
  SpreadClassMass.correlation _ _ _ _ _ _ _ _ _ (nonempty _ _ _ f) (conjugation_action _ _ _ _ f)

theorem mass (c : Counts) (Y : PTm 2) (p r k s D z y : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (prime : Γ ⊢[PRAAx] Primes.prime p)
    (hs : Γ ⊢[PRAAx] le (two*s) (pred p)) (hd : Γ ⊢[PRAAx] le one D)
    (h : Γ ⊢[PRAAx] c.tests p r k s D z) :
    let G := survivors p (dimension r k) s
    let x := parameters p (dimension r k) s
    (Γ ⊢[PRAAx] price (support p r k s * ap2 (sumF c.size) D z) D (correlations Y conjugate G G x y)) →
    (Γ ⊢[PRAAx] positive (qsub (naturalPoint two) (meanEnergy Y conjugate G G x y))) := by
  intro G x estimate
  have hn : Γ ⊢[PRAAx] le one (dimension r k) := by unfold dimension; ipra_le!
  have f : Γ ⊢[PRAAx] field p (dimension r k) := .andI hp (.andI hn prime)
  exact SpreadClassMass.mass_bound _ _ _ _ _ _ _ _ _ (nonempty _ _ _ f) (conjugation_action _ _ _ _ f)
    (SpreadClassMass.pay _ _ _ _ hd (sum_canonical _ _ _) estimate (c.aggregate _ _ _ _ _ _ hp hs h))

#print axioms correlation_formula
#print axioms mass

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadSplit
