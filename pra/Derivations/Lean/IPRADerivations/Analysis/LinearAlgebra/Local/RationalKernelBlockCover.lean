import IPRADerivations.Analysis.LinearAlgebra.Local.RationalKernelBlocks
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalRetainedCoverage

/-! # Arranging raw kernel addresses without losing coverage

Move the witness to its assigned block and read the same modulus
and multiplier at the new address. -/

set_option autoImplicit false
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable

open_ipra
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.GeneratedModels (theory)
open LeanProofs.IPRA.Foundations.GeneratedModels.AssignedBlocks (assigned place)
open RationalCosetCode (subst_latticeMem)

variable {b : ClassTable} {M : PRAModel} {x : M.V} {f g : PTm 2} {N i j : PTm 1}

theorem CandidateCover.blocks (c : b.CandidateCover M x f N) (hn : le one N ∈ theory M x)
    {L : PTm 1} (fit : ∀ i, lt i N ∈ theory M x → active M x f i →
      lt (inst2 g i (var 0)) L ∈ theory M x) :
    (b.blockRows N).CandidateCover M x (assigned f g N) (N * L) := by
  intro p T hp high k
  obtain ⟨i,hi,ai,eq,inc⟩ := c p T hp high k
  obtain ⟨j,hj,hit,back⟩ := place hn hi ai (fit i hi ai)
  refine ⟨j,hj,hit,?_⟩
  rw [(blockRows_at b N j).1,(blockRows_at b N j).2]
  refine ⟨ipra_fact [back,eq] => (congrInst2 b.m back (.eqRefl (var 0))).eqTrans eq,?_⟩
  intro X ix mx
  have same := ipra_fact [back] => congrInst2 b.T back (.eqRefl (var 0))
  unfold left
  ipra_derive [same,mem := inc X ix mx]
  ipra_rw [same] using [subst_latticeMem,subst_idealKernel]
  exact mem

#print axioms CandidateCover.blocks

end LeanProofs.IPRA.Analysis.RationalIntegralRepresentation.ClassTable
