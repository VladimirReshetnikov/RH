import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.PairedDecisionVariation
import IPRADerivations.Analysis.FiniteOperations.FiniteDifferences.SignedLexStability

/-! # Linear variation bound for a signed lexicographic comparison

Along a line, each coordinate may have its own difference table. Two
orders per coordinate suffice regardless of how many later positions
refer to a given prefix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RowVariation

open_ipra
open LeanProofs.IPRA.Foundations
open LeanProofs.IPRA.IntOrder (selector_congr)
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)

def coordinateDifferences (M : PRAModel) (x : M.V) (f : ZT 2) (X : PTm 2) (C d N : PTm 1) : Prop :=
  ∀ j, lt j C ∈ theory M x → ∃ T, differences M x T d N ∧
    ∀ i, le i N ∈ theory M x → ZT.eq (entry T zero (pairT i (var 0)))
      (SignedLex.entry f (inst2 X i (var 0)) j) ∈ theory M x

def comparisonRow (f : ZT 2) (X Y : PTm 2) : PTm 3 :=
  SignedLex.weakBit f (inst2 X (var 0) (var 2)) (inst2 Y (var 0) (var 2)) (var 1)

theorem comparisonRow_at {n : ℕ} (f : ZT 2) (X Y : PTm 2) (i j z : PTm n) :
    inst3 (comparisonRow f X Y) i j z =
      SignedLex.weakBit f (inst2 X i z) (inst2 Y i z) j := by
  unfold comparisonRow
  rw [inst3,SignedLex.subst_weakBit,subst_inst2,subst_inst2]
  rfl

variable {M : PRAModel} {x : M.V} {f : ZT 2} {X Y p : PTm 2} {C d N : PTm 1}

theorem coordinateDifferences.comparison
    (left : coordinateDifferences M x f X C d N) (right : coordinateDifferences M x f Y C d N)
    (j : PTm 1) (hj : lt j C ∈ theory M x) :
    boundedIndicator M x (pull (colB (comparisonRow f X Y)) (pairT j (var 0))) N d := by
  obtain ⟨u,du,ru⟩ := left j hj
  obtain ⟨v,dv,rv⟩ := right j hj
  refine du.le_bit dv fun i hi => ?_
  rw [inst2_pull,inst1_var]
  ipra_derive [a := ru i hi,b := rv i hi]
  refine (Fubini.col_pt _ _ _ _).eqTrans ?_
  rw [comparisonRow_at]
  let A := SignedLex.entry f (inst2 X i (var 0)) j
  let B := SignedLex.entry f (inst2 Y i (var 0)) j
  refine (selector_le A B).eqSymm.eqTrans (.eqTrans (selector_congr ?_) (selector_le _ _))
  ipra_zlc -a + b

theorem boundedIndicator.lexBit
    (left : coordinateDifferences M x f X C d N) (right : coordinateDifferences M x f Y C d N)
    (read : ∀ i, le i N ∈ theory M x → (inst2 p i (var 0) ≐
      SignedLex.lexBit f (inst2 X i (var 0)) (inst2 Y i (var 0)) C) ∈ theory M x) :
    boundedIndicator M x p N ((d+d)*C) := by
  refine boundedIndicator.of_paired_tests ?_ (left.comparison right) (right.comparison left) ?_
  · intro i hi
    ipra_derive [e := read i hi]
    exact le_congr e.eqSymm (.eqRefl _) (lexBit_le _ _ _ _)
  · intro i hi a b
    have fit := ipra_fact [hi] => le_of_lt (a := i) hi
    have e := lexBit_stable (f := f) (C := C) (M := M) (x := x)
      (X := inst2 X i (var 0)) (Y := inst2 Y i (var 0))
      (U := inst2 X (succ i) (var 0)) (V := inst2 Y (succ i) (var 0))
      (fun j hj => by simpa only [comparisonRow_at] using a j hj)
      (fun j hj => by simpa only [comparisonRow_at] using b j hj)
    ipra_derive [h := read i fit,k := read (succ i) hi,e]
    exact h.eqTrans (e.eqTrans k.eqSymm)

#print axioms comparisonRow_at
#print axioms coordinateDifferences.comparison
#print axioms boundedIndicator.lexBit

end LeanProofs.IPRA.Analysis.RowVariation
