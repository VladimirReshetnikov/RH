import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalPointIdentity
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryMovingRankBounds
import IPRADerivations.Foundations.GeneratedModels.FirstCoverReaders
import IPRADerivations.Foundations.GeneratedModels.TupleBounds

/-! # Sizes of ordinary class lists and their products

Every stage uses the actual length of the list at the selected rank.
The bound on a list depends only on the original input, even when
the choice of rank depends on the common stabilization cutoff. -/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 62000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace

open_ipra
open LeanProofs.IPRA.Analysis.RationalDoubleCoset (TransportLevel codeRows codeIndex
  code_length_positive)
open LeanProofs.IPRA.ClockedDescent (inst1_congr)
open LeanProofs.IPRA.Foundations.GeneratedModels
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalLiftKernel.Program (classes)
open TerminalLiftTuple (small count)

variable {M : PRAModel} {x : M.V} {F : TransportLevel} {d X U c N y b t m : PTm 1}

theorem FamilyBounds.class_size (h : FamilyBounds M x F d (rankInput X) U c N y)
    (complete : FirstCover.Simultaneous M x
      (movingRelation F codeRows codeIndex d (rankInput X) U c) N b y)
    (ht : lt t N ∈ theory M x) :
    let R := movingRelation F codeRows codeIndex d (rankInput X) U c
    let r := FirstCover.length R b (pairT t y)
    le one r ∈ theory M x ∧ le r (classes (inst1 X y)) ∈ theory M x := by
  have labels := h.labels codeRows codeIndex t ht
  refine ⟨code_length_positive (complete t ht) labels,?_⟩
  have upper := (labels b).length_le
  rw [classes_at,rankInput_at,← classes_at] at upper
  rw [← classes_at]
  ipra_derive [upper]
  exact le_congr (.eqRefl _) (inst1_congr (classes X) (snd_pair t y)) upper

theorem FamilyBounds.tuples (h : FamilyBounds M x F d (rankInput X) U c N y)
    (complete : FirstCover.Simultaneous M x
      (movingRelation F codeRows codeIndex d (rankInput X) U c) N b y)
    (tag : PTm 2) (fit : ∀ j, lt j m ∈ theory M x → lt (inst2 tag j (var 0)) N ∈ theory M x) :
    let R := movingRelation F codeRows codeIndex d (rankInput X) U c
    let r := FirstCover.radix R tag b y
    let S := classes (inst1 X y)
    small r (var 0) m S ∈ theory M x ∧ le one (count r (var 0) m) ∈ theory M x ∧
      le (count r (var 0) m) (pw S m) ∈ theory M x := by
  refine tuple_bounds _ _ _ _ ?_
  intro j hj
  rw [FirstCover.radix_at]
  exact h.class_size complete (fit j hj)

#print axioms FamilyBounds.class_size
#print axioms FamilyBounds.tuples

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryMovingTrace
