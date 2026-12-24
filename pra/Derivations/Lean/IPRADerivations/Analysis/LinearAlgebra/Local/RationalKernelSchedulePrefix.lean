import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelSchedule

/-! # Reading the cutoff on the retained table

The slot of a retained entry is the quotient of its original
address by the block width. This makes membership in any initial
group of blocks a comparison on the retained entry itself. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.AssignedBlocks (assigned_iff)
open LeanProofs.IPRA.Foundations.GeneratedModels

variable {b : ClassTable} {M : PRAModel} {x : M.V} {f : PTm 2} {N t B : PTm 1}

private theorem Candidates.scheduled_slot (h : b.Candidates M x f N) (hn : le one N ∈ theory M x)
    (ht : lt t (b.prefixSize f N B (succ two)) ∈ theory M x) :
    let a := FirstCover.entry ((b.blockRows N).scan (b.scheduleFlag f N B)) (N * succ two) (var 0) t
    (kernelSlot ((b.scheduled f N B).modulus t) ((b.scheduled f N B).degree t) b.v B ≐ quo a N) ∈ theory M x := by
  intro a
  have on := ((h.blocks hn (b.slots B) (N * succ two)).kept ht).2
  have slot := (assigned_iff.mp on).2
  rw [slots_at] at slot
  have read := retained_at (b.blockRows N) (b.scheduleFlag f N B) (N * succ two) t
  unfold degree scheduled
  rw [read.1,read.2,(blockRows_at b N a).1,(blockRows_at b N a).2]
  exact slot

theorem Candidates.scheduled_prefix (h : b.Candidates M x f N) (hn : le one N ∈ theory M x)
    (ht : lt t (b.prefixSize f N B (succ two)) ∈ theory M x) (k : PTm 1) :
    lt t (b.prefixSize f N B k) ∈ theory M x ↔
      lt (kernelSlot ((b.scheduled f N B).modulus t) ((b.scheduled f N B).degree t) b.v B) k ∈ theory M x := by
  have slot := h.scheduled_slot hn ht
  have pos := ipra_fact [hn] => Common.pos_of_one_le hn
  exact (FirstCover.entry_lt_iff (J := N*k) ht).symm.trans
    ⟨fun low => ipra_fact [pos,slot,low] =>
      lt_congr slot.eqSymm (.eqRefl _) (Division.quo_lt_of_lt_mul pos low),
    fun low => ipra_fact [pos,slot,low] =>
      Division.lt_mul_of_quo_lt pos (lt_congr slot (.eqRefl _) low)⟩

#print axioms Candidates.scheduled_prefix

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
