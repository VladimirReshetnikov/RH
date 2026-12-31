import IPRADerivations.Core.BoundedSums
import IPRADerivations.Foundations.GeneratedModels.FirstCoverLabels
import IPRADerivations.Foundations.GeneratedModels.FirstCoverSimultaneous

/-! # Complete lookup tables for a bounded family of labeled lists

A single unary program bounds the number of labels on each list
from the list number and the original input. Take its finite maximum
to obtain a joint bound, even when the individual bounds differ. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover

open_ipra
open ModelCompleteness (PRAModel)
open RangeMaximum (mx le_mx)

def LabeledFamily (M : PRAModel) (x : M.V) (R : PTm 3) (N y K : PTm 1)
    (active : PTm 1 → PTm 1 → Prop) :=
  ∀ t, lt t N ∈ theory M x → ∀ i,
    Labels M x R i (pairT t y) (inst1 K (pairT t y)) (active t)

variable {M : PRAModel} {x : M.V} {R : PTm 3} {N b y K i j t : PTm 1}
variable {active : PTm 1 → PTm 1 → Prop}

private def boundBody (K : PTm 1) : PTm 2 := inst1 K (pairT (var 0) (var 1))

private theorem bound_at (K t y : PTm 1) :
    inst2 (boundBody K) t y = inst1 K (pairT t y) := by
  change Syn.subst ![t,y] (boundBody K) = _
  simp only [boundBody,subst_inst1,subst_pairT,Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]

theorem LabeledFamily.joint (h : LabeledFamily M x R N y K active) :
    JointBound M x R N y := by
  refine ⟨mx (boundBody K) N y,?_⟩
  intro t ht n
  ipra_derive [ht,low := (h t ht n).length_le]
  have high := le_mx (boundBody K) (x := y) ht
  rw [bound_at] at high
  exact le_trans low high

theorem LabeledFamily.self_iff (h : LabeledFamily M x R N y K active)
    (ht : lt t N ∈ theory M x) : Matches M x R (pairT t y) i i ↔ active t i := by
  apply (h t ht (succ i)).self_iff
  ipra_derive []
  exact Order.lt_succ_of_le (le_refl _)

theorem LabeledFamily.lookup (h : LabeledFamily M x R N y K active)
    (complete : Simultaneous M x R N b y) (ht : lt t N ∈ theory M x) (hi : active t i) :
    let z := pairT t y
    let k := code R b z i
    lt k (length R b z) ∈ theory M x ∧ Matches M x R z (entry R b z k) i :=
  (complete t ht).code_spec ((h.self_iff ht).mpr hi)

theorem LabeledFamily.code_iff (h : LabeledFamily M x R N y K active)
    (complete : Simultaneous M x R N b y) (ht : lt t N ∈ theory M x)
    (hi : active t i) (hj : active t j) :
    Matches M x R (pairT t y) i j ↔
      (code R b (pairT t y) i ≐ code R b (pairT t y) j) ∈ theory M x :=
  (complete t ht).code_iff (Labels.symmetricOnSelf (h t ht))
    ((h.self_iff ht).mpr hi) ((h.self_iff ht).mpr hj)

#print axioms LabeledFamily.joint
#print axioms LabeledFamily.self_iff
#print axioms LabeledFamily.lookup
#print axioms LabeledFamily.code_iff

end LeanProofs.IPRA.Foundations.GeneratedModels.FirstCover
