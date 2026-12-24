import IPRADerivations.Foundations.HistogramPrefixCount
import IPRADerivations.Foundations.GeneratedModels.BoundedTermInduction

/-! # Comparing two histogram entries by inclusion of their fibers

Every address counted on the left must be counted on the right.
The keys, programs and parameters may differ. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.NaturalHistogram

open_ipra
open ModelCompleteness (PRAModel)
open GeneratedModels (theory mem_neg_iff)
open GeneratedModels.TermHull (bounded_induction BoundedTest)

theorem count_le_of_inclusion {M : PRAModel} {x : M.V} {g h : PTm 2} {N y z u v : PTm 1}
    (inc : ∀ i, lt i N ∈ theory M x → (inst2 g i y ≐ u) ∈ theory M x →
      (inst2 h i z ≐ v) ∈ theory M x) :
    le (count g N y u) (count h N z v) ∈ theory M x := by
  let row (f : PTm 2) (a b : PTm 1) := count f (var 0) (Syn.shift a) (Syn.shift b)
  let φ := le (row g y u) (row h z v)
  refine bounded_induction (M := M) (x := x)
    (P := fun i => le (count g i y u) (count h i z v) ∈ theory M x)
    N (BoundedTest.qf (φ := φ) trivial) ?_ ?_ ?_
  · intro i
    simp only [φ,row,subst_le,subst_count,Syn.subst_var,Syn.inst_zero,Syn.subst_inst_shift]
  · ipra_derive []
    exact le_congr (count_zero _ _ _).eqSymm (count_zero _ _ _).eqSymm (le_refl zero)
  · intro i hi ih
    by_cases hit : (inst2 g i y ≐ u) ∈ theory M x
    · ipra_derive [hit,both := inc i hi hit,ih]
      exact le_congr (count_take hit).eqSymm (count_take both).eqSymm (Order.succ_le_succ ih)
    · ipra_derive [miss := mem_neg_iff.mpr hit,ih]
      exact le_congr (count_skip miss).eqSymm (count_succ h i z v).eqSymm
        (le_trans ih (le_add_right _ _))

#print axioms count_le_of_inclusion

end LeanProofs.IPRA.Foundations.NaturalHistogram
