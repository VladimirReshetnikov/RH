import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridExtraction

/-! # Compare the parts of a box with a selected sublattice count

The geometric application supplies a key, a selection and their
counting identities. Only the full test needs a line estimate.
The selected test may oscillate with the lattice spacing. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ResidueGrid

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open CloseExtrema (close close_mono)
open ModelCompleteness (PRAModel)


variable {M : PRAModel} {x : M.V} {F G p : PTm 2} {L q d z c h a : PTm 1}

theorem regular.selected_partition {K R V J : PTm 1} (reg : regular M x F (L*q) d K)
    (hL : le one L ∈ theory M x) (hq : le one q ∈ theory M x)
    (g : EqualBlocks.grouping M x p (pw q d) z c h) (ha : lt a c ∈ theory M x)
    (pick : selection M x F G p L q d z h a)
    (full : (R ≐ ap2 (sumF F) (pw (L*q) d) (var 0)) ∈ theory M x)
    (part : (V ≐ ap2 (sumF G) (pw (L*q) d) (var 0)) ∈ theory M x)
    (cap : le (h*(d*(pw L (pred d)*K))) J ∈ theory M x) :
    LatticeCount.partition M x c R (fun t => close J t V ∈ theory M x) := by
  obtain ⟨f,y,total,rows⟩ := reg.blocks hL hq g ha
  refine ⟨f,y,ipra_fact [full,total] => full.eqTrans total,?_⟩
  intro k hk
  ipra_derive [bound := rows k hk,eq := pick.total hL hq g ha,part,cap]
  have e := (part.eqTrans eq).eqSymm
  have b := close_mono bound cap
  exact .andI (le_congr (.eqRefl _) (congrAdd e (.eqRefl _)) b.andE₁)
    (le_congr e (.eqRefl _) b.andE₂)

#print axioms regular.selected_partition

end LeanProofs.IPRA.Analysis.ResidueGrid
