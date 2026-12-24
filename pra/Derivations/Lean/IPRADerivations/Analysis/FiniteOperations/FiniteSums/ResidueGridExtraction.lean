import IPRADerivations.Analysis.FiniteOperations.FiniteSums.EqualBlockExtraction
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridBlocks
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridSelection

/-! # The selected box sum equals the corresponding group count

Only the selection identity and the bijective placement of the
residue words are required. This equality holds before imposing
a variation bound on the original test. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ResidueGrid

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)


variable {M : PRAModel} {x : M.V} {F G p : PTm 2} {L q d z c h a : PTm 1}

theorem selection.total (pick : selection M x F G p L q d z h a)
    (hL : le one L ∈ theory M x) (hq : le one q ∈ theory M x)
    (g : EqualBlocks.grouping M x p (pw q d) z c h) (ha : lt a c ∈ theory M x) :
    (ap2 (sumF G) (pw (L*q) d) (var 0) ≐ groupCount F p L q d z h a) ∈ theory M x := by
  ipra_derive [hL,hq,b := g.extract pick.grids ha]
  exact (partition_sum G d (var 0) hL hq).eqTrans b

#print axioms selection.total

end LeanProofs.IPRA.Analysis.ResidueGrid
