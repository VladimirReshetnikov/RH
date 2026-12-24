import IPRADerivations.Analysis.FiniteOperations.FiniteSums.EqualBlockSelection

/-! # Recover one block from a selection on the original interval

Sum the selected blocks in key order. A single Kronecker delta
remains, so the result is the chosen block of the unfiltered sum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.EqualBlocks

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory sum_eq_model)
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (ordered params block_sum_at)
open LeanProofs.IPRA.BlockSum (blkB)

variable {M : PRAModel} {x : M.V} {F G p : PTm 2} {N z y t c h i a : PTm 1}

theorem grouping.extract (g : grouping M x p N z c h)
    (pick : selects M x F G p N z y t h a) (ha : lt a c ∈ theory M x) :
    (ap2 (sumF G) N t ≐ block F p N z y h a) ∈ theory M x := by
  have e := sum_eq_model (M := M) (x := x) (blkB (ordered G p)) (dB (blkB (ordered F p))) c
    (pairT h (params N z t)) (pairT a (pairT h (params N z y))) (by
      intro k hk
      rw [inst2_dB]
      ipra_derive [b := g.selected_block pick hk]
      exact b.eqTrans (congrMul (Common.congrEqb (fst_pair _ _).eqSymm (.eqRefl _))
        (congrInst2 _ (.eqRefl _) (snd_pair _ _).eqSymm)))
  ipra_derive [range := g.range,inj := g.inj,size := g.size,e,ha]
  exact (block_sum_at G t range inj size).eqTrans (e.eqTrans (sum_delta _ ha))

#print axioms grouping.extract

end LeanProofs.IPRA.Analysis.EqualBlocks
