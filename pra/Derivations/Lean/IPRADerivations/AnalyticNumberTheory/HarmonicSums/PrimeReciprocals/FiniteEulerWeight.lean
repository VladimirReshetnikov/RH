import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicEulerChain
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DampedWeightBound

/-! # Bounding an undamped prime weight by an initial determinant estimate

The first N of the J rows have prime values q ≤ 2^L. A test W selects
rows in this prefix, and their multipliers must equal the damped inverse
factors. The entire list is allowed to have repetitions and a composite
tail. If |det S₀| ≤ h and |det Sⱼ| ≥ 1, the original selected weight
raised to r is at most 2 · 2^(dr) · 2^r · h. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open DeterminantErrorSchedule (exponent mass)
open GaussianCharacteristicSensitivity (sensitivity)
open GaussianRationalL1 (scalarAbs)
open GeneratedModels (theory)
open GeneratedModels.TermHull (bounded_iff)
open HarmonicUpper (localFactor harmonic_euler_chain)
open ModelCompleteness (PRAModel)
open NaturalHistogram (count subst_count)
open QuadraticProduct (amplifier amplifier_bound)
open RationalAbsoluteProduct (abs_nonnegative)
open RationalArgmin (rationalLE)
open RationalFiniteProduct (adjusted product)
open RationalGaussianEmbedding (scalarOne)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalSignedInteger (natCode)
open WeightedSelection (base selected weight denominator)

variable {M : PRAModel} {x : M.V}

private theorem amplifier_cap {g : PTm 2} {J X d : PTm 1} (r : PTm 1)
    (fit : ∀ i, lt i J ∈ theory M x → lt (inst2 g i (var 0)) X ∈ theory M x)
    (cap : ∀ t, lt t X ∈ theory M x → le (count g J (var 0) t) d ∈ theory M x) :
    rationalLE (product (amplifier g r) J (var 0)) (natCode (pw two (d*r))) ∈ theory M x := by
  let y := (var 0 : PTm 1)
  have allFit := (bounded_iff M x (lt (inst2 g (var 0) (Syn.shift y)) (Syn.shift X)) trivial J).mpr
    (by simpa only [subst_lt,subst_inst2,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using fit)
  have allCap := (bounded_iff M x (le (count g (Syn.shift J) (Syn.shift y) (var 0))
    (Syn.shift d)) trivial X).mpr (by
      simpa only [subst_le,subst_count,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift] using cap)
  ipra_derive [allFit,allCap]
  have h := (amplifier_bound g r X J (var 0) d allFit allCap).andE₂
  rw [inst1_var] at h
  exact h

theorem Family.euler_weight {g q : PTm 2} {N d L : PTm 1}
    (S F W : PTm 2) (J r B m C h : PTm 1)
    (family : Family M x g q N (var 0) (var 0) (pw two L) d)
    (cut : le N J ∈ theory M x) (hd : le d C ∈ theory M x)
    (hm : le one m ∈ theory M x) (width : le (num 12*d*L) m ∈ theory M x) :
    let y := (var 0 : PTm 1)
    let K := sensitivity r B
    let V := exponent (pw two (d*r)) K C m
    let U := mass C m V
    let D := pw two V
    let X := pw two (m*V)
    (∀ i, lt i J ∈ theory M x → lt (inst2 g i y) X ∈ theory M x) →
    (∀ t, lt t X ∈ theory M x → le (count g J y t) d ∈ theory M x) →
    (∀ i, lt i J ∈ theory M x → localFactor M x (inst2 S i y) (inst2 S (succ i) y)
      (inst2 F i y) r B (succ (succ (inst2 g i y))) U D) →
    (∀ i, lt i N ∈ theory M x → selected M x W i y →
      adjusted (inst2 F i y) (inst2 (base g) i y) (inst2 (scale q m D) i y)
        (inst2 (removed q m D) i y) r ∈ theory M x) →
    rationalLE (scalarAbs (determinant (inst2 S zero y) r)) (natCode h) ∈ theory M x →
    rationalLE scalarOne (scalarAbs (determinant (inst2 S J y) r)) ∈ theory M x →
    le (pw (weight g W N y) r) (two*pw two (d*r)*pw (two * denominator g N y) r*h) ∈ theory M x := by
  intro y K V U D X fit cap steps chosen high last
  have low := harmonic_euler_chain S F g J r B m C d hm hd fit cap steps last
  refine Family.weight_bound m D F (amplifier g r) W r (pw two (d*r)) _ h family cut ?_ ?_
    (L := L) ?_ ?_ ?_ chosen low (amplifier_cap r fit cap) ?_ high
  · rw [inst1_var]
    ipra_derive []
    exact pw_one_le Common.one_le_two V
  · rw [inst1_var]
    ipra_derive [hm]
    exact Common.one_le_mul _ _ (pw_one_le Common.one_le_two L) hm
  · ipra_derive []
    exact le_refl _
  · rw [inst1_var]
    exact width
  · intro i hi
    ipra_derive [h := (steps i hi).step.to_link.step_bound]
    exact .andI h.andE₁ (.andI h.andE₂.andE₁ h.andE₂.andE₂.andE₁)
  · ipra_derive []
    exact abs_nonnegative _

#print axioms Family.euler_weight

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
