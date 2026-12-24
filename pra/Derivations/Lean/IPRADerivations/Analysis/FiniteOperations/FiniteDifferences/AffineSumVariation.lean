import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AbsoluteVariation
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.AffineSumTable

/-! # Variation of an absolute cutoff on a signed affine sum

It suffices to identify the given test at positions up to the last
endpoint. The difference table may use a different implementation. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.AffineDifference

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.IntOrder (zabs zabs_congr)
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open NaturalMinimum (choose)
open RowVariation (boundedIndicator within within_at)

theorem absolute_value {Γ : List (Fm PTm 1)} (A B C : ZT 2) (d R t i : PTm 1) :
    Γ ⊢[PRAAx] inst2 (within (sumTable A B C d R) t) i (var 0) ≐
      choose (zabs (total A B C d R zero i (var 0))) t :=
  (within_at _ _ _).eqTrans (Common.congrEqb
    (congrMonus (zabs_congr (ZT.toZ_eq (sum_entry A B C d R zero i))) (.eqRefl _)) (.eqRefl _))

theorem absolute_variation {M : PRAModel} {x : M.V} {f : PTm 2} (A B C : ZT 2) (d R t N : PTm 1)
    (values : ∀ i, le i N ∈ theory M x →
      (inst2 f i (var 0) ≐ choose (zabs (total A B C d R zero i (var 0))) t) ∈ theory M x) :
    boundedIndicator M x f N (d+d) := by
  refine ((sum_differences M x A B C d R N).within t).congr ?_
  intro i hi
  ipra_derive [value := values i hi]
  exact (absolute_value A B C d R t i).eqTrans value.eqSymm

#print axioms absolute_value
#print axioms absolute_variation

end LeanProofs.IPRA.Analysis.AffineDifference
