import IPRADerivations.Analysis.FiniteOperations.FiniteSums.ResidueGridTotal

/-! # A dilation estimate from residue grids

Use the fine box at the dilated cutoff. Its all-zero residue grid
must recover the original count. The test program can change with
the scale, while the coarse side and variation bound stay fixed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.ResidueGrid

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)

open LatticeCount (dilationError)

variable {M : PRAModel} {x : M.V} {S : PTm 1 → PTm 1} {d v L K : PTm 1}

theorem dilation (hL : le one L ∈ theory M x)
    (boxes : ∀ q, le one q ∈ theory M x → ∃ F,
      regular M x F (L*q) d K ∧
      (S (pw q d*v) ≐ ap2 (sumF F) (pw (L*q) d) (var 0)) ∈ theory M x ∧
      (S v ≐ count F L q d zero (var 0)) ∈ theory M x) :
    dilationError M x S d v (d*(pw L (pred d)*K)) := by
  intro q hq
  obtain ⟨F,reg,full,coarse⟩ := boxes q hq
  have zero_fit : lt zero (pw q d) ∈ theory M x := ipra_fact [hq] => pw_one_le hq d
  ipra_derive [full,coarse,bound := reg.total hL hq zero_fit]
  have scaled := congrMul (.eqRefl (pw q d)) coarse.eqSymm
  exact .andI (le_congr full.eqSymm (congrAdd scaled (.eqRefl _)) bound.andE₁)
    (le_congr scaled (congrAdd full.eqSymm (.eqRefl _)) bound.andE₂)

#print axioms dilation

end LeanProofs.IPRA.Analysis.ResidueGrid
