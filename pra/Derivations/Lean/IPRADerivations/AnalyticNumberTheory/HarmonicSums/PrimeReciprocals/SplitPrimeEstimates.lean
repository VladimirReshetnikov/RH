import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SieveDegreeOne
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SingleLabelSieve
import IPRADerivations.Foundations.GeneratedModels.RepeatedSelectionBounds

/-! # Two bounds for products over completely split primes

The arithmetic input includes a map from the good degree-one rows
upstairs onto the selected rows downstairs, with n lifts of equal
norm over each. The two estimates may use different tables upstairs.
Only the lower bound charges the loss from removing factors. -/

set_option autoImplicit false
set_option maxHeartbeats 850000
set_option maxRecDepth 7500

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations
open BinaryDamping (sorted)
open GeneratedModels (theory of_derivation)
open ModelCompleteness (PRAModel)
open NaturalHistogram (boundedCopies count)
open ReciprocalSquareProduct (admissible)
open WeightedSelection (denominator repeats selected weight)

variable {M : PRAModel} {x : M.V} {U S h g W u : PTm 2} {A F : PTm 3}
  {N n y I J r K a d L C : PTm 1}

theorem productTable.split_lower {b : PTm 2} {E X k B R : PTm 1}
    (table : productTable M x g W u A F I J r E K X a)
    (lift : repeats M x g U S h I N (var 0) y n)
    (size : ∀ l, lt l E ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x)
    (long : le (pw two k) K ∈ theory M x)
    (early : ∀ l, lt l (pw two k) ∈ theory M x → le (inst2 u l (var 0)) (C * succ l) ∈ theory M x)
    (cut : le I J ∈ theory M x) (copies : boundedCopies M x b R J (var 0) d)
    (missing : ∀ i, lt i J ∈ theory M x → le I i ∈ theory M x →
      admissible M x B (inst2 b i (var 0)) (inst2 g i (var 0)))
    (blocks : le L (two * (two + k)) ∈ theory M x) :
    le (L * pw (denominator U N y) n)
      (two * (two * C * pw (succ (succ B)) d) * pw (weight U S N y) n) ∈ theory M x := by
  apply lift.lower
  have bound := table.degree_one_growth (V := zero) size long early cut copies (by
    intro i hi off
    rcases GeneratedModels.mem_or_iff.mp (of_derivation (M := M) (x := x) .nil (lt_or_le i I)) with lt | ge
    · exact False.elim (off ⟨lt,by
        simp only [selected,inst2,PTm.subst_zero]
        exact of_derivation .nil (.eqRefl zero)⟩)
    exact missing i hi ge)
  ipra_derive [bound,blocks]
  refine le_trans (mul_le_mul_right _ blocks) ?_
  exact le_congr (by ipra_ring) (by ipra_ring) (mul_le_mul_left two bound)

theorem productTable.split_upper {Z : PTm 1}
    (lift : repeats M x g U S h I N (var 0) y n)
    (cut : le I J ∈ theory M x) (hd : le d C ∈ theory M x)
    (degree : le one d ∈ theory M x) (size : le one L ∈ theory M x)
    (hz : le (num 3*C) Z ∈ theory M x) :
    let z := (var 0 : PTm 1)
    let X := sieveCutoff one d L C Z
    productTable M x g W u A F I J r (C*X) K X a →
    (∀ t, lt t I ∈ theory M x →
      (Primes.prime (succ (succ (inst2 g t z))) ⋏
        le (succ (succ (inst2 g t z))) (pw two L)) ∈ theory M x) →
    (∀ t, lt t J ∈ theory M x → le (succ (succ (inst2 g t z))) X ∈ theory M x) →
    (∀ b, lt b X ∈ theory M x → le (count g J z b) d ∈ theory M x) →
    sorted M x u (C*X) →
    (∀ l, lt l (C*X) ∈ theory M x → le one (inst2 u l z) ∈ theory M x ∧
      lt l (C*inst2 u l z) ∈ theory M x) →
    le (pw (weight U S N y) n) (coefficient d one Z * L * pw (denominator U N y) n) ∈ theory M x := by
  intro z X table small fit cap order bounds
  exact lift.upper (productTable.single_bound cut hd degree size hz table.single small fit cap order bounds)

#print axioms productTable.split_lower
#print axioms productTable.split_upper

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
