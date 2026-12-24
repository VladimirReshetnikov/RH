import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelSlot
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelBlockCover
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalPrimeDegreeProduct
import IPRADerivations.Foundations.GeneratedModels.FirstCoverPrefix

/-! # Scheduling the kernel candidates

Assign each candidate a slot using its degree on the reference
ideal. Place the candidates in three blocks before choosing the
first covering addresses. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.AssignedBlocks (assigned)
open LeanProofs.IPRA.Foundations.GeneratedModels

variable (b : ClassTable) (f : PTm 2) (N B : PTm 1)

def slots : PTm 2 := kernelSlot b.m b.degreeProgram (inst1 b.v (var 1)) (inst1 B (var 1))

theorem slots_at (i : PTm 1) :
    inst2 (b.slots B) i (var 0) = kernelSlot (b.modulus i) (b.degree i) b.v B := by
  change Syn.subst ![i,var 0] (b.slots B) = _
  simp only [slots,subst_kernelSlot,subst_inst1,Syn.subst_var,
    Matrix.cons_val_one,Matrix.cons_val_zero,inst1_var]
  rw [← degreeProgram_at b i]
  rfl

def scheduleFlag := assigned f (b.slots B) N

def scheduled := (b.blockRows N).retained (b.scheduleFlag f N B) (N * succ two)

def prefixSize (k : PTm 1) := (b.blockRows N).keptCount (b.scheduleFlag f N B) (N * k)

theorem prefixSize_mono {M : PRAModel} {x : M.V} {i j : PTm 1} (h : le i j ∈ theory M x) :
    le (b.prefixSize f N B i) (b.prefixSize f N B j) ∈ theory M x :=
  FirstCover.length_mono _ _ (ipra_fact [h] => mul_le_mul_left N h)

variable {b f N}

theorem CandidateCover.scheduled_cover {M : PRAModel} {x : M.V}
    (c : b.CandidateCover M x f N) (hn : le one N ∈ theory M x) :
    (b.blockRows N).CandidateCover M x (b.scheduleFlag f N B) (N * succ two) := by
  refine c.blocks hn ?_
  intro i _ _
  rw [slots_at]
  ipra_derive []
  exact kernelSlot_bound _ _ _ _

#print axioms slots_at
#print axioms prefixSize_mono
#print axioms CandidateCover.scheduled_cover

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
