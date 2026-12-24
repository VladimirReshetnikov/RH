import IPRADerivations.Analysis.FiniteOperations.FiniteSums.EqualBlockPartition
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridComparison
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridPartition

/-! # Group residue grids into families of the same size

Reindex the residue words by any injective key into their own
interval. If each group has h words, a group count differs from
any chosen group count by at most h times the single-grid bound. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ResidueGrid

open_ipra
open LeanProofs.IPRA.Foundations
open CloseExtrema (close)
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)

open NaturalDistance (absd_congr)

def groupCount (F p : PTm 2) (L q d z h a : PTm 1) :=
  EqualBlocks.block (grids F) p (pw q d) z (gridData L q d (var 0)) h a

theorem regular.blocks {M : PRAModel} {x : M.V} {F p : PTm 2} {L q d K z c h a : PTm 1}
    (reg : regular M x F (L*q) d K)
    (hL : le one L ∈ theory M x) (hq : le one q ∈ theory M x)
    (g : EqualBlocks.grouping M x p (pw q d) z c h) (ha : lt a c ∈ theory M x) :
    LatticeCount.partition M x c (ap2 (sumF F) (pw (L*q) d) (var 0))
      (fun t => close (h*(d*(pw L (pred d)*K))) t (groupCount F p L q d z h a) ∈ theory M x) := by
  have total := ipra_fact [hL,hq] => partition_sum F d (var 0) hL hq
  refine g.block_partition total ?_ ha
  intro r s hr hs
  ipra_derive [bound := reg.compare hL hq hr hs]
  exact le_congr (absd_congr (grid_at _ _ _ _ _ _).eqSymm (grid_at _ _ _ _ _ _).eqSymm)
    (.eqRefl _) bound

#print axioms regular.blocks

end LeanProofs.IPRA.Analysis.ResidueGrid
