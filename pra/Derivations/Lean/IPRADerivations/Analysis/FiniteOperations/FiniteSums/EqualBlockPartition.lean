import IPRADerivations.Analysis.FiniteOperations.FiniteSums.EqualBlockSums
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.LatticeCountComparison

/-! # Partition a count into nearly equal blocks

Each block has h summands. Compare it to a chosen block before
adding up the errors, so the per-block allowance has no factor
for the number of blocks. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.EqualBlocks

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (ordered params block_sum_at)
open LeanProofs.IPRA.BlockSum (blkB)
open NaturalDistance (absd le_absd_l le_absd_r)
open CloseExtrema (close)

variable {M : PRAModel} {x : M.V} {F p : PTm 2} {N z y c h a E R : PTm 1}

theorem grouping.block_partition (g : grouping M x p N z c h)
    (total : (R ≐ ap2 (sumF F) N y) ∈ theory M x)
    (gap : ∀ r s, lt r N ∈ theory M x → lt s N ∈ theory M x →
      le (absd (inst2 F r y) (inst2 F s y)) E ∈ theory M x)
    (ha : lt a c ∈ theory M x) :
    LatticeCount.partition M x c R (fun t => close (h*E) t (block F p N z y h a) ∈ theory M x) := by
  refine ⟨blkB (ordered F p),pairT h (params N z y),?_,?_⟩
  · ipra_derive [total,range := g.range,inj := g.inj,size := g.size]
    exact total.eqTrans (block_sum_at F y range inj size)
  · intro i hi
    ipra_derive [bound := g.block_distance gap hi ha]
    exact .andI (le_trans (le_absd_l _ _) (add_le_add_left _ bound))
      (le_trans (le_absd_r _ _) (add_le_add_left _ bound))

#print axioms grouping.block_partition

end LeanProofs.IPRA.Analysis.EqualBlocks
