import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableEulerParameters
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedSieve
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedCounts
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedDegrees

/-! # An Euler upper estimate for the computed prime list

The hypotheses about factors, the length of the sieve and the
rank of each row follow from the order and the construction.
Only local maximality, label action and lattice data are needed
in addition to the input ideal and positivity hypotheses. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.AnalyticNumberTheory.PrimeDigitCharge
open RationalFiniteSum (dyadicCost)

variable {M : PRAModel} {x : M.V} {E e d D A r L H : PTm 1}
variable {W : PTm 2} {act : PTm 3}

theorem euler_weight_upper (ord : orderData E e d D ∈ theory M x)
    (a : fullIdeal E A d ∈ theory M x) (size : le one L ∈ theory M x)
    (rank : le one r ∈ theory M x) (hH : le one H ∈ theory M x) :
    let b := eulerTable E e d D A r L H
    let B := pw two L
    let g := (b.orderedRows B).degreeTail
    let N := b.orderedCount B one
    b.MaximalBelow M x →
    (b.orderedRows B).withPartners.LabelAction M x W N (b.orderedCount B two) r act →
    scaledLabelLattices M x (tableSizes E e d D b.v) (tableLabels E e d D b.v act) r b.count H d →
    le (pw (WeightedSelection.weight g W N (var 0)) r)
      (coefficient d r (dyadicCost H d + num 3 * b.C) * L *
        pw (WeightedSelection.denominator g N (var 0)) r) ∈ theory M x := by
  intro b B g N h action data
  obtain ⟨cap,hd⟩ := euler_capacity (M := M) (x := x) E e d D A r L H
  have degree := ipra_fact [ord] => ord.andE₂.andE₂.andE₂.andE₂
  have valid := ordered_valid (b := b) ord a cap h B
  have sieve := ordered_sieve (b := b) ord a cap h (euler_positive ord A r L H) action
  exact productTable.weight_bound_of_scaled_lattices (ordered_cut b B) hd degree size rank hH degree
    sieve (fun _ ht => ordered_small ord valid ht) (fun _ ht => ordered_fit ord valid ht)
    (ordered_degree_copies ord valid).cap (tableSizes_sorted E e d D b.v b.limit)
    (tableSizes_bounds b.v ord cap) data

#print axioms euler_weight_upper

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
