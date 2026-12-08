import IPRADerivations.Analysis.Barnes.FunctionalEquations.Glaisher.GaussianBarnesGlaisherFinite
import IPRADerivations.Analysis.Barnes.FunctionalEquations.Glaisher.GaussianBarnesGlaisherIncrement
import IPRADerivations.Analysis.Names.Rates.Perturbations.GaussianNamedDifferenceRate
import IPRADerivations.Analysis.Gamma.Ratios.Wendel.GaussianGammaRationalWendelUniform
import IPRADerivations.Analysis.Names.Arithmetic.NameTactics

/-!
# Exact named successor law for the Glaisher logarithm approximants

The original weighted log prefix advances by its next actual term.
Combining its logarithmic weight with the next approximation leaves the
same weight on the original positive rational logarithm of `(N+1)/N`.
-/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianBarnesGlaisherSuccessor

open_ipra
open GaussianBarnesGlaisherFinite (nameF data sumData squareQuarter)
open GaussianBarnesGlaisherQuartic (negativeWeight correction)
open GaussianBarnesGlaisherIncrement (cube cube_positive)
open GaussianGammaCanonicalExponent (constantF)
open GaussianNameArithmetic (addF addData)
open GaussianNameEquivalence (crossEquivalent cross_symm)
open GaussianNamedInverseRate (independentRate)
open GaussianNamedRateComposition (leadingNumerator leadingDenominator)
open GaussianNamedGammaHalfShift (constant_sum)
open GaussianRationalHorner (qzero positive_product)
open GaussianRationalNaturalScale (naturalPoint)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem successor (N : PTm n) (hN : Γ ⊢[PRAAx] le one N) :
    Γ ⊢[PRAAx] crossEquivalent nameF (addF nameF GaussianBarnesGlaisherIncrement.nameF)
      (data (succ N)) (addData (data N) (GaussianBarnesGlaisherIncrement.data N)) := by
  have hS := GaussianBarnesGlaisherFinite.sum_append (Γ := Γ) N
  have hDiff := GaussianPositiveRationalLogarithm.original_logarithm_difference (succ N) N
    (.andI (zero_lt_succ _) hN)
  have hW := constant_sum (Γ := Γ) (naturalPoint (succ N)) (negativeWeight (succ N)) (negativeWeight N)
    (GaussianBarnesGlaisherFinite.weight_step (Γ := Γ) N)
  have hQ := constant_sum (Γ := Γ) (squareQuarter N) (correction N) (squareQuarter (succ N))
    (GaussianBarnesGlaisherFinite.quarter_step (Γ := Γ) N)
  have hb0 : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN GaussianPositiveRationalLogarithm.baseF N :=
    GaussianGammaFiniteApproximantName.log_regular N hN
  have hb1 : Γ ⊢[PRAAx] GaussianEuclideanDistanceName.pointCN GaussianPositiveRationalLogarithm.baseF (succ N) :=
    GaussianGammaFiniteApproximantName.log_regular (succ N) (zero_lt_succ _)
  dsimp only [GaussianBarnesGlaisherFinite.weightedF, GaussianBarnesGlaisherFinite.row,
    GaussianBarnesGlaisherFinite.weightedData] at hS
  dsimp only [GaussianPositiveRationalLogarithm.differenceF,
    GaussianPositiveRationalLogarithm.differenceData] at hDiff
  dsimp only [GaussianBarnesGlaisherFinite.nameF, GaussianBarnesGlaisherFinite.data,
    GaussianBarnesGlaisherFinite.weightedF, GaussianBarnesGlaisherFinite.weightedData,
    GaussianBarnesGlaisherIncrement.nameF, GaussianBarnesGlaisherIncrement.data,
    GaussianBarnesGlaisherIncrement.weightedF, GaussianBarnesGlaisherIncrement.weightedData]
  ipra_name_ring with [GaussianBarnesGlaisherFinite.sum_regular (Γ := Γ) N,
    GaussianBarnesGlaisherFinite.sum_regular (Γ := Γ) (succ N),
    hb0, hb1,
    GaussianPositiveRationalLogarithm.name_regular (succ N) N (.andI (zero_lt_succ _) hN),
    hS, hDiff, hW, hQ]

theorem successor_rate (N : PTm n) (hN : Γ ⊢[PRAAx] le two N) :
    Γ ⊢[PRAAx] independentRate nameF nameF (data (succ N)) (data N) two (cube N) := by
  let G := GaussianBarnesGlaisherIncrement.nameF
  let x := data N
  let y := GaussianBarnesGlaisherIncrement.data N
  let D := cube N
  let A := leadingNumerator zero one two D
  let B := leadingDenominator one D
  have h1 := le_trans (le_succ_self one) hN
  have hd := cube_positive N h1
  have hb : Γ ⊢[PRAAx] le one B := positive_product _ _ (le_refl one) hd
  have hx := GaussianBarnesGlaisherFinite.regular N h1
  have sums := GaussianNamedAddRate.independent_rate nameF G nameF constantF x y x qzero zero one two D (le_refl one) hd
    (GaussianNamedDifferenceRate.self_rate nameF x hx) (GaussianBarnesGlaisherIncrement.increment_rate N hN)
  have zero : Γ ⊢[PRAAx] crossEquivalent (addF nameF constantF) nameF (addData x qzero) x := by
    ipra_name_ring with [hx]
  have result := GaussianNamedRateTransport.transport (addF nameF G) (addF nameF constantF) nameF nameF
    (addData x y) (addData x qzero) (data (succ N)) x A B hb sums (successor N h1) (cross_symm _ _ _ _ zero)
  exact GaussianNamedRateRadius.weaken _ _ _ _ A B two D hb hd
    (le_of_eq_add (d := LeanProofs.ConciseIPRA.PTm.zero) (by unfold A B leadingNumerator leadingDenominator; ipra_ring))
    result

theorem actual_Glaisher_logarithm_approximants_successor_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
    (le one (var 0) ⟶ crossEquivalent nameF (addF nameF GaussianBarnesGlaisherIncrement.nameF)
      (data (succ (var 0))) (addData (data (var 0)) (GaussianBarnesGlaisherIncrement.data (var 0)))) :=
  closeUniv 1 (.impI (successor _ Prf.hyp0))

theorem actual_Glaisher_logarithm_approximants_summable_successor_closed : ([] : List (Fm PTm 0)) ⊢[PRAAx] univ 1
    (le two (var 0) ⟶ independentRate nameF nameF (data (succ (var 0))) (data (var 0)) two (cube (var 0))) :=
  closeUniv 1 (.impI (successor_rate _ Prf.hyp0))

end LeanProofs.IPRA.Analysis.GaussianBarnesGlaisherSuccessor
