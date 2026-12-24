import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.QuadraticSelection
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.DyadicSieveWeight
import IPRADerivations.Foundations.GeneratedModels.PrefixWeightExtension

/-! # A lower bound for the selected degree-one factors

The first N positions may include the good degree-one primes in any
order. The other factors either lie over a small base or have size
at least the square of their base. All positions over one base
together count at most d times. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.Analysis.ReciprocalSquareProduct (admissible full_le)
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open NaturalHistogram (boundedCopies)
open WeightedSelection (weight denominator positive selected restrictTo restrict_iff weight_restrict)

theorem productTable.degree_one_growth {M : PRAModel} {x : M.V} {g W u b V : PTm 2} {A F : PTm 3}
    {I J r E K X a k C N B d L : PTm 1} (h : productTable M x g W u A F I J r E K X a)
    (size : ∀ l, lt l E ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x)
    (long : le (pw two k) K ∈ theory M x)
    (early : ∀ l, lt l (pw two k) ∈ theory M x → le (inst2 u l (var 0)) (C * succ l) ∈ theory M x)
    (cut : le N J ∈ theory M x) (copies : boundedCopies M x b L J (var 0) d)
    (missing : ∀ i, lt i J ∈ theory M x →
      ¬ (lt i N ∈ theory M x ∧ selected M x V i (var 0)) →
      admissible M x B (inst2 b i (var 0)) (inst2 g i (var 0))) :
    le ((two + k) * denominator g N (var 0))
      (two * C * pw (succ (succ B)) d * weight g V N (var 0)) ∈ theory M x := by
  have loss := full_le (W := restrictTo N V) copies
    (fun i hi off => missing i hi (fun kept => off (restrict_iff.mpr kept)))
  ipra_derive [loss,harmonic := h.growth size long early,eq := weight_restrict g V cut,
    pos := positive (D := M) (x := x) g J (var 0)]
  apply Common.mul_cancel_le pos
  have bound := le_trans harmonic (mul_le_mul_left _ loss)
  refine le_congr (by ipra_ring) ?_ (mul_le_mul_right (denominator g N (var 0)) bound)
  ipra_lc 𝔞 (two * C * pw (succ (succ B)) d) * natEq eq

#print axioms productTable.degree_one_growth

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
