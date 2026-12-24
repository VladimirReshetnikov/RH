import IPRADerivations.Analysis.FiniteOperations.FiniteSums.SumDistance
import IPRADerivations.Combinatorics.InjectionSum
import IPRADerivations.Foundations.FiniteSetExponential

/-! # Compare blocks of a reindexed sum

If any two summands differ by at most E, then any two blocks of
length h differ by at most hE. The key identifies a block and
position for each index, with no ordering assumption on values. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.EqualBlocks

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open BoundedInverse (boundedPreimage bounded_preimage_spec boundedRange boundedInjective)
open LeanProofs.IPRA.Combinatorics.FiniteRetraction (ordered ordered_at params)
open LeanProofs.IPRA.BlockSum (blkB blk_at)
open NaturalDistance (absd absd_congr)

structure grouping (M : PRAModel) (x : M.V) (p : PTm 2) (N z c h : PTm 1) : Prop where
  range : boundedRange p N z ∈ theory M x
  inj : boundedInjective p N z ∈ theory M x
  size : (c*h ≐ N) ∈ theory M x

def block (F p : PTm 2) (N z y h i : PTm 1) :=
  inst2 (blkB (ordered F p)) i (pairT h (params N z y))

variable {M : PRAModel} {x : M.V} {F p : PTm 2} {N z y c h i j a E : PTm 1}

theorem grouping.member (g : grouping M x p N z c h)
    (hi : lt i c ∈ theory M x) (hj : lt j h ∈ theory M x) :
    (lt (boundedPreimage p N z (i*h+j)) N ⋏
      (inst2 p (boundedPreimage p N z (i*h+j)) z ≐ i*h+j)) ∈ theory M x := by
  ipra_derive [range := g.range,inj := g.inj,size := g.size,hi,hj]
  exact bounded_preimage_spec p N z _ range inj
    (lt_congr (.eqRefl _) size (FiniteSetExponential.pair_lt hi hj))

theorem entry_at {n : ℕ} {Γ : List (Fm PTm n)} (F p : PTm 2) (N z y h i j : PTm n) :
    Γ ⊢[PRAAx] inst2 (offB (ordered F p)) j (pairT (i*h) (params N z y)) ≐
      inst2 F (boundedPreimage p N z (i*h+j)) y :=
  (inst2_offB_pair _ _ _ _).eqTrans (ordered_at _ _ _ _ _ _)

theorem grouping.block_distance (g : grouping M x p N z c h)
    (gap : ∀ r s, lt r N ∈ theory M x → lt s N ∈ theory M x →
      le (absd (inst2 F r y) (inst2 F s y)) E ∈ theory M x)
    (hi : lt i c ∈ theory M x) (ha : lt a c ∈ theory M x) :
    le (absd (block F p N z y h i) (block F p N z y h a)) (h*E) ∈ theory M x := by
  have total := CoordinateLines.sum_distance (M := M) (x := x) (K := E)
    (offB (ordered F p)) (offB (ordered F p)) h (pairT (i*h) (params N z y))
    (pairT (a*h) (params N z y)) (by
      intro j hj
      have left := ipra_fact [e := g.member hi hj] => e.andE₁
      have right := ipra_fact [e := g.member ha hj] => e.andE₁
      ipra_derive [bound := gap _ _ left right]
      exact le_congr (absd_congr (entry_at _ _ _ _ _ _ _ _).eqSymm
        (entry_at _ _ _ _ _ _ _ _).eqSymm) (.eqRefl _) bound)
  ipra_derive [total]
  exact le_congr (absd_congr (blk_at _ _ _ _).eqSymm (blk_at _ _ _ _).eqSymm) (.eqRefl _) total

#print axioms grouping.member
#print axioms entry_at
#print axioms grouping.block_distance

end LeanProofs.IPRA.Analysis.EqualBlocks
