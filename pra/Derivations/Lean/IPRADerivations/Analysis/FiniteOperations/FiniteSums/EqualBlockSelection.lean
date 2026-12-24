import IPRADerivations.Analysis.FiniteOperations.FiniteSums.EqualBlockSums
import IPRADerivations.Foundations.GeneratedModels.SumScale

/-! # Selecting one block by the quotient of a key

At key i h + j the quotient is i. The selection factor is therefore
constant across each block and can be taken outside the inner sum. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.EqualBlocks

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory sum_scale_model)
open ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (ordered params)
open LeanProofs.IPRA.BlockSum (blk_at)

variable {M : PRAModel} {x : M.V} {F G p : PTm 2} {N z y t c h i a : PTm 1}

def selects (M : PRAModel) (x : M.V) (F G p : PTm 2) (N z y t h a : PTm 1) : Prop :=
  ∀ r, lt r N ∈ theory M x →
    (inst2 G r t ≐ eqb a (quo (inst2 p r z) h) * inst2 F r y) ∈ theory M x

theorem grouping.selected_block (g : grouping M x p N z c h)
    (pick : selects M x F G p N z y t h a) (hi : lt i c ∈ theory M x) :
    (block G p N z t h i ≐ eqb a i * block F p N z y h i) ∈ theory M x := by
  have e := sum_scale_model (M := M) (x := x) (offB (ordered G p)) (offB (ordered F p)) h
    (pairT (i*h) (params N z t)) (pairT (i*h) (params N z y)) (eqb a i) (by
      intro j hj
      have inside := g.member hi hj
      have bit := pick _ (ipra_fact [inside] => inside.andE₁)
      ipra_derive [inside,bit,hj]
      have pos := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
      have q := (congrAp2 quoF inside.andE₂ (.eqRefl _)).eqTrans
        (FiniteSetExponential.pair_fst pos hj)
      exact (entry_at _ _ _ _ _ _ _ _).eqTrans (bit.eqTrans
        (congrMul (Common.congrEqb (.eqRefl _) q) (entry_at _ _ _ _ _ _ _ _).eqSymm)))
  ipra_derive [e]
  exact (blk_at _ _ _ _).eqTrans (e.eqTrans (congrMul (.eqRefl _) (blk_at _ _ _ _).eqSymm))

#print axioms grouping.selected_block

end LeanProofs.IPRA.Analysis.EqualBlocks
