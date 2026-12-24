import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicEulerApproximation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DampedFixedFactor
import IPRADerivations.Foundations.GeneratedModels.PrefixSelection

/-! # Choosing the multipliers for a finite sieve

On selected rows in the prescribed prefix use the exact determinant
of a fixed action. Everywhere else use the quadratic upper bound. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open WeightedSelection (base selected chooseFactor choose_yes choose_no)
open GaussianEuclideanDistanceName (fraction)
open HarmonicUpper (sieveStep localFactor)
open QuadraticProduct (amplifier amplifier_at)
open RationalArgmin (rationalLE)
open RationalDivision (rationalEq_of_eq)
open RationalFiniteProduct (adjusted)
open RationalFiniteSum (sum)
open RationalPermutationMatrix (fixesAll)

def multipliers (g W : PTm 2) (N r m D : PTm 1) :=
  chooseFactor N W (fixedFactor g r m D) (amplifier g r)

variable {M : PRAModel} {x : M.V} {W g H B : PTm 2} {N J i r m V U K : PTm 1}

theorem selected_adjustment (g : PTm 2) (r m D : PTm 1)
    (hi : lt i N ∈ theory M x) (hw : selected M x W i (var 0)) :
    adjusted (inst2 (multipliers g W N r m D) i (var 0)) (inst2 (base g) i (var 0))
      (inst2 (scale (primeNorm g) m D) i (var 0))
      (inst2 (removed (primeNorm g) m D) i (var 0)) r ∈ theory M x := by
  have h := choose_yes (f := fixedFactor g r m D) (g := amplifier g r) hi hw
  ipra_derive [h]
  exact fixed_adjusted g r m D i h.eqSymm

theorem multiplier_step {p : PTm 2} {z S T : PTm 1}
    (data : sieveStep M x J m V (succ (succ (inst2 g i (var 0)))) H B S T r p z)
    (fix : lt i N ∈ theory M x → selected M x W i (var 0) → fixesAll p r z ∈ theory M x)
    (hm : le two m ∈ theory M x)
    (mass : rationalLE (sum H J (var 0)) (fraction U one) ∈ theory M x)
    (weight : rationalLE (sum B J (var 0)) (fraction K one) ∈ theory M x) :
    localFactor M x S T (inst2 (multipliers g W N r m (pw two V)) i (var 0))
      r K (succ (succ (inst2 g i (var 0)))) U (pw two V) := by
  have hq : le one (succ (succ (inst2 g i (var 0)))) ∈ theory M x := by
    ipra_derive []
    exact Common.one_le_succ _
  apply data.local_factor hm hq mass weight
  by_cases hit : lt i N ∈ theory M x ∧ selected M x W i (var 0)
  · refine Or.inr ⟨fix hit.1 hit.2,?_⟩
    have h := choose_yes (f := fixedFactor g r m (pw two V)) (g := amplifier g r) hit.1 hit.2
    rw [fixed_at] at h
    ipra_derive [h]
    exact rationalEq_of_eq h.eqSymm
  · have h := choose_no (f := fixedFactor g r m (pw two V)) (g := amplifier g r) hit
    rw [amplifier_at,inst1_var] at h
    left
    ipra_derive [h]
    exact rationalEq_of_eq h.eqSymm

#print axioms selected_adjustment
#print axioms multiplier_step

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
