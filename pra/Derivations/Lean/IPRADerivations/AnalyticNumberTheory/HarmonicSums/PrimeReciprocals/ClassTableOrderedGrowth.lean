import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalCartesianPermutation
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedSieve
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableOrderedCounts
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.ClassTableMissingFactors
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalDenseTablePrefix
import IPRADerivations.AnalyticNumberTheory.HarmonicSums.PrimeReciprocals.SieveDegreeOne

/-! # Euler growth from the degree-one prefix

The label action can be trivial for the lower estimate. The first
block uses the full sieve cutoff. Only degree-one entries above
the exceptional range have to be selected. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations
open GeneratedModels (of_derivation)
open RationalPermutationSum (permutes_identity)

theorem trivial_action {M : PRAModel} {x : M.V} (b : ClassTable)
    (W : PTm 2) (N J r : PTm 1) : b.LabelAction M x W N J r (var 1) := by
  refine ⟨fun _ _ hj => hj,fun j _ => of_derivation .nil (.eqRefl j),?_⟩
  intro t _
  exact ⟨var 0,var 0,zero,of_derivation .nil (permutes_identity r zero),
    fun _ j _ _ => of_derivation .nil (.eqRefl j),
    fun _ _ => of_derivation .nil (.allI (.impI (.eqRefl _)))⟩

variable {b : ClassTable} {M : PRAModel} {x : M.V} {B t : PTm 1}
variable {V : PTm 2} {C k : PTm 1}

theorem ordered_growth (ord : orderData b.E b.e b.d b.D ∈ theory M x)
    (a : fullIdeal b.E b.A b.d ∈ theory M x)
    (cap : le (tableFactor b.e b.d b.D) b.C ∈ theory M x) (h : b.MaximalBelow M x)
    (hv : le one b.v ∈ theory M x)
    (dense : rowDensity M x b.E b.e b.d b.D C)
    (fit : le (C * pw two k) b.v ∈ theory M x)
    (keep : ∀ t, lt t (b.orderedCount b.v one) ∈ theory M x →
      le (two + B) ((b.orderedRows b.v).modulus t) ∈ theory M x →
      WeightedSelection.selected M x V t (var 0)) :
    let g := (b.orderedRows b.v).degreeTail
    let N := b.orderedCount b.v one
    le ((two + k) * WeightedSelection.denominator g N (var 0))
      (two * C * pw (succ (succ B)) b.d * WeightedSelection.weight g V N (var 0)) ∈ theory M x := by
  intro g N
  have valid := ordered_valid ord a cap h b.v
  have sieve := ordered_sieve ord a cap h hv
    ((b.orderedRows b.v).withPartners.trivial_action V N (b.orderedCount b.v two) one)
  have pos : le one (pw two k) ∈ theory M x := by
    ipra_derive []
    exact pw_one_le Common.one_le_two k
  exact sieve.degree_one_growth (fun l hl => (tableSizes_bounds b.v ord cap l hl).1)
    (dense.length ord pos fit) (fun _ hl => dense.early ord fit hl) (ordered_cut b b.v)
    (ordered_base_copies ord valid) (fun _ ht => ordered_missing ord valid keep ht)

#print axioms trivial_action
#print axioms ordered_growth

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
