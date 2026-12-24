import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.Reindexing.RationalPartialPullback
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.WeightedSums.RationalMaskDifference

/-! # Pulling back a selection with a cutoff -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalPartialReindex

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory mem_or_iff)
open RationalArgmin (rationalEq_congr)
open RationalDivision (rationalEq_of_eq)
open RationalMask (pick)

theorem pull_pick {M : PRAModel} {x : M.V} {P : Prop} {p g : PTm 2} {i N w : PTm 1}
    (data : lt (inst2 p i (var 0)) N ∈ theory M x →
      pick M x P (inst2 g (inst2 p i (var 0)) (var 0)) w) :
    pick M x (P ∧ lt (inst2 p i (var 0)) N ∈ theory M x)
      (inst2 (pull p g N) i (var 0)) w := by
  constructor
  · rintro ⟨hp,hi⟩
    ipra_derive [e := pull_inside g hi,h := (data hi).1 hp]
    exact rationalEq_congr e.eqSymm (.eqRefl _) h
  · intro off
    have cases : (lt (inst2 p i (var 0)) N ⋎ le N (inst2 p i (var 0))) ∈ theory M x := by
      ipra_derive []
      exact lt_or_le _ _
    rcases mem_or_iff.mp cases with hi|hi
    · ipra_derive [e := pull_inside g hi,h := (data hi).2 fun hp => off ⟨hp,hi⟩]
      exact rationalEq_congr e.eqSymm (.eqRefl _) h
    · exact ipra_fact [e := pull_outside g hi] => rationalEq_of_eq e

#print axioms pull_pick

end LeanProofs.IPRA.Analysis.RationalPartialReindex
