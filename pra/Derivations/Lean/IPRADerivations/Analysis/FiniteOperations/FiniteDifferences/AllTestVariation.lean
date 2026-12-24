import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.BooleanVariation
import IPRADerivations.Foundations.BooleanBits

/-! # Variation of a bit recognizing simultaneous success

The output can be computed independently of the test family.
Only its characterization at one is needed at each position. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory mem_or_iff)
open ModelCompleteness (PRAModel)

variable {M : PRAModel} {x : M.V}

theorem equal_of_bit_iff {a b : PTm 1}
    (ha : BooleanBits.Bit a ∈ theory M x) (hb : BooleanBits.Bit b ∈ theory M x)
    (same : (a ≐ one) ∈ theory M x ↔ (b ≐ one) ∈ theory M x) :
    (a ≐ b) ∈ theory M x := by
  rcases mem_or_iff.mp ha with az | ao
  · rcases mem_or_iff.mp hb with bz | bo
    · exact ipra_fact [az,bz] => az.eqTrans bz.eqSymm
    · exact ipra_fact [ao := same.mpr bo,bo] => ao.eqTrans bo.eqSymm
  · exact ipra_fact [ao,bo := same.mp ao] => ao.eqTrans bo.eqSymm

theorem boundedIndicator.of_all {F : PTm 3} {p : PTm 2} {C N K : PTm 1}
    (bit : ∀ i, le i N ∈ theory M x → BooleanBits.Bit (inst2 p i (var 0)) ∈ theory M x)
    (tests : ∀ j, lt j C ∈ theory M x →
      boundedIndicator M x (pull (colB F) (pairT j (var 0))) N K)
    (values : ∀ i, le i N ∈ theory M x → ((inst2 p i (var 0) ≐ one) ∈ theory M x ↔
      ∀ j, lt j C ∈ theory M x → (inst3 F i j (var 0) ≐ one) ∈ theory M x)) :
    boundedIndicator M x p N (K*C) := by
  refine boundedIndicator.of_tests ?_ tests ?_
  · intro i hi
    rcases mem_or_iff.mp (bit i hi) with off | on
    · ipra_derive [off]
      exact le_congr off.eqSymm (.eqRefl _) (zero_le _)
    · exact ipra_fact [on] => Order.le_of_eq on
  · intro i hi stable
    have fit := ipra_fact [hi] => le_of_lt (a := i) hi
    refine equal_of_bit_iff (bit i fit) (bit (succ i) hi) ?_
    rw [values i fit,values (succ i) hi]
    constructor
    · intro all j hj
      exact ipra_fact [e := stable j hj,h := all j hj] => e.eqSymm.eqTrans h
    · intro all j hj
      exact ipra_fact [e := stable j hj,h := all j hj] => e.eqTrans h

#print axioms equal_of_bit_iff
#print axioms boundedIndicator.of_all

end LeanProofs.IPRA.Analysis.RowVariation
