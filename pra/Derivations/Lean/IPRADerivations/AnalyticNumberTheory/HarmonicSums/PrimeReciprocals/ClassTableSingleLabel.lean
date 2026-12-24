import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableBalancedUpper
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedGrowth
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalMaskTransport

/-! # Upper estimate for any selection at rank one

The identity class map identifies the two filters since zero
is the only possible input. Every selected factor fixes that
label, so no separate action data are needed. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge

variable {M : PRAModel} {x : M.V} {E e d D r L : PTm 1}
variable {W : PTm 2} {act : PTm 3}

theorem single_balanced (ord : orderData E e d D ∈ theory M x) :
    ClassMask.balanced M x E e d D one (var 1) := by
  intro i j _ hj
  have eq := ipra_fact [hj] => Order.eq_zero_of_lt_one hj
  refine ClassMask.count_eq (F := var 0) (G := var 0) ord ord ?_ ?_
  · intro a on hit
    refine ⟨on,?_,GeneratedModels.of_derivation .nil (.eqRefl a)⟩
    dsimp only at hit ⊢
    rw [label_column_at] at hit ⊢
    exact ipra_fact [eq,hit] => eq.eqTrans hit
  · intro a on hit
    refine ⟨on,?_,GeneratedModels.of_derivation .nil (.eqRefl a)⟩
    dsimp only at hit ⊢
    rw [label_column_at] at hit ⊢
    exact ipra_fact [eq,hit] => eq.eqSymm.eqTrans hit

theorem single_upper (ord : orderData E e d D ∈ theory M x)
    (size : le one L ∈ theory M x) (W : PTm 2) :
    let b := upperTable E e d D one L
    let B := pw two L
    let g := (b.orderedRows B).degreeTail
    let N := b.orderedCount B one
    b.MaximalBelow M x →
    le (WeightedSelection.weight g W N (var 0))
      (upperCoefficient e d D one * L * WeightedSelection.denominator g N (var 0)) ∈ theory M x := by
  intro b B g N h
  have rank : le one one ∈ theory M x := GeneratedModels.of_derivation .nil (le_refl _)
  have upper := balanced_upper ord size rank (single_balanced ord) h
    ((b.orderedRows B).withPartners.trivial_action W N (b.orderedCount B two) one)
  exact ipra_fact [upper] => le_congr (pw_one _) (congrMul (.eqRefl _) (pw_one _)) upper

#print axioms single_balanced
#print axioms single_upper

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
