import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridComparison
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridPartition
import IPRADerivations.Analysis.Inequalities.NonnegativeArithmetic.LatticeCountComparison

/-! # Compare a box with repeated copies of one residue grid

Choose any residue word. Each grid contributes at most the
surface error relative to this choice. The full count has
exactly q^d such contributions. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ResidueGrid

open_ipra
open LeanProofs.IPRA.Foundations
open CloseExtrema (close)
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)

open NaturalDistance (le_absd_l le_absd_r)

variable {M : PRAModel} {x : M.V} {F : PTm 2} {L q d K s : PTm 1}

theorem regular.partition (reg : regular M x F (L*q) d K)
    (hL : le one L ∈ theory M x) (hq : le one q ∈ theory M x) (hs : lt s (pw q d) ∈ theory M x) :
    LatticeCount.partition M x (pw q d) (ap2 (sumF F) (pw (L*q) d) (var 0))
      (fun t => close (d*(pw L (pred d)*K)) t (count F L q d s (var 0)) ∈ theory M x) := by
  refine ⟨grids F,gridData L q d (var 0),?_,?_⟩
  · exact ipra_fact [hL,hq] => partition_sum F d (var 0) hL hq
  · intro r hr
    ipra_derive [bound := reg.compare hL hq hr hs]
    exact .andI
      (le_congr (grid_at _ _ _ _ _ _).eqSymm (.eqRefl _)
        (le_trans (le_absd_l _ _) (add_le_add_left _ bound)))
      (le_congr (.eqRefl _) (congrAdd (grid_at _ _ _ _ _ _).eqSymm (.eqRefl _))
        (le_trans (le_absd_r _ _) (add_le_add_left _ bound)))

theorem regular.total (reg : regular M x F (L*q) d K)
    (hL : le one L ∈ theory M x) (hq : le one q ∈ theory M x) (hs : lt s (pw q d) ∈ theory M x) :
    close (pw q d * (d*(pw L (pred d)*K))) (ap2 (sumF F) (pw (L*q) d) (var 0))
      (pw q d * count F L q d s (var 0)) ∈ theory M x :=
  (reg.partition hL hq hs).bound (fun _ h => h)

#print axioms regular.partition
#print axioms regular.total

end LeanProofs.IPRA.Analysis.ResidueGrid
