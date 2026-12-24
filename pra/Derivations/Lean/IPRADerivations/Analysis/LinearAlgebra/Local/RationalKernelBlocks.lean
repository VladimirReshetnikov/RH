import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelScan
import IPRADerivations.Foundations.GeneratedModels.AssignedBlocks

/-! # Reading the kernel candidates in blocks

Each block reads the original list. The active flag tests whether
the row was assigned to that block. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.AssignedBlocks (assigned assigned_iff)

def blockRows (b : ClassTable) (N : PTm 1) : ClassTable :=
  let read (r : PTm 2) := inst2 r (rem (var 0) (inst1 N (var 1))) (var 1)
  { b with T := read b.T, m := read b.m, S := read b.S }

theorem blockRows_at (b : ClassTable) (N j : PTm 1) :
    (b.blockRows N).modulus j = b.modulus (rem j N) ∧
      (b.blockRows N).left j = b.left (rem j N) := by
  have read (r : PTm 2) :
      Syn.subst ![j,var 0] (inst2 r (rem (var 0) (inst1 N (var 1))) (var 1)) =
      inst2 r (rem j N) (var 0) := by
    simp only [subst_inst2,rem,subst_ap2,subst_inst1,Syn.subst_var,Matrix.cons_val_one,
      Matrix.cons_val_zero,inst1_var]
  exact ⟨read b.m,read b.T⟩

variable {b : ClassTable} {M : PRAModel} {x : M.V} {f g : PTm 2} {N i j : PTm 1}

theorem Candidates.blocks (h : b.Candidates M x f N) (hn : le one N ∈ theory M x)
    (g : PTm 2) (L : PTm 1) :
    (b.blockRows N).Candidates M x (assigned f g N) L := by
  have hr (j : PTm 1) := ipra_fact [hn] => (div_mod_at (x := j) (Common.pos_of_one_le hn)).andE₂
  refine ⟨h.order,?_,?_,?_⟩
  · intro j _ hit
    rw [(blockRows_at b N j).1]
    exact h.modulus _ (hr j) (assigned_iff.mp hit).1
  · intro j _ hit
    rw [(blockRows_at b N j).1]
    exact h.bound _ (hr j) (assigned_iff.mp hit).1
  · intro j _ hit
    rw [(blockRows_at b N j).1,(blockRows_at b N j).2]
    exact h.kernel _ (hr j) (assigned_iff.mp hit).1

#print axioms blockRows_at
#print axioms Candidates.blocks

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
