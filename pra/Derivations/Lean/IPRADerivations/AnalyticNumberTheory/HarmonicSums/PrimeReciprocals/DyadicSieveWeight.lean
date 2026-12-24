import IPRADerivations.AnalyticNumberTheory.HarmonicSums.Elementary.HarmonicReciprocalMesh
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.MultiplicationEulerWeight
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ReciprocalSieveWeight

/-! # Growth of the full Euler product from a prefix of small sizes

For k dyadic blocks only the first 2^k occupied positions need
the upper bound u(l) ≤ C(l+1). The product uses all J factors. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open HarmonicSieve (survivors_list)
open HarmonicUpper.Division (live_iff)
open ModelCompleteness (PRAModel)
open WeightedSelection (weight denominator)

theorem productTable.growth {M : PRAModel} {x : M.V} {g W u : PTm 2} {A F : PTm 3}
    {N J r E K X a k C : PTm 1}
    (h : productTable M x g W u A F N J r E K X a)
    (size : ∀ l, lt l E ∈ theory M x → le one (inst2 u l (var 0)) ∈ theory M x)
    (long : le (pw two k) K ∈ theory M x)
    (early : ∀ l, lt l (pw two k) ∈ theory M x → le (inst2 u l (var 0)) (C * succ l) ∈ theory M x) :
    le ((two + k) * denominator g J (var 0)) (two * C * weight g zero J (var 0)) ∈ theory M x := by
  have bound := (h.division size).action.weight_lower size
  refine (survivors_list _ _ E zero).growth (WeightedSelection.positive g J _)
    (ipra_fact [long,len := h.length] => le_trans long len) size ?_ bound
  intro l hl
  refine ⟨?_,early l hl⟩
  rw [live_iff _ _ _ _ (by ipra_derive []; exact zero_le J)]
  refine ⟨ipra_fact [hl,long] => lt_of_lt_of_le hl long,?_⟩
  intro t ht
  exact False.elim (show Fm.bot ∈ theory M x from ipra_fact [ht] => lt_zero_absurd _ ht)

#print axioms productTable.growth

end LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
