import IPRADerivations.Analysis.FiniteOperations.FiniteSums.CoordinateLines
import IPRADerivations.Analysis.FiniteOperations.FiniteSums.SumDistance

/-! # Aggregate line estimates over a rectangular array

Use H slabs, each with D lines of length L. A uniform bound
K on the difference of the line sums contributes H D K to
the total, independent of the number L of points per line. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.CoordinateLines

open_ipra
open LeanProofs.IPRA.Foundations
open GeneratedModels (theory)
open ModelCompleteness (PRAModel)
open NaturalDistance

open LeanProofs.IPRA.BlockSum (blkB blk_at block_sum)

variable {M : PRAModel} {x : M.V} {K : PTm 1}

def lineSum (F : PTm 2) (L D h l y : PTm 1) :=
  ap2 (sumF (colB (cells F))) L (pairT l (pairT (h*L) (pairT D y)))

theorem slab_distance (F G : PTm 2) (L D h y z : PTm 1)
    (lines : ∀ l, lt l D ∈ theory M x →
      le (absd (lineSum F L D h l y) (lineSum G L D h l z)) K ∈ theory M x) :
    le (absd (inst2 (blkB (blkB F)) h (pairT L (pairT D y)))
      (inst2 (blkB (blkB G)) h (pairT L (pairT D z)))) (D*K) ∈ theory M x := by
  have total := sum_distance (pB (cells F)) (pB (cells G)) D
    (pairT L (pairT (h*L) (pairT D y))) (pairT L (pairT (h*L) (pairT D z))) (K := K) (M := M) (x := x) (by
      intro l hl
      ipra_derive [bound := lines l hl]
      exact le_congr (absd_congr (pB_at _ _ _ _).eqSymm (pB_at _ _ _ _).eqSymm) (.eqRefl _) bound)
  ipra_derive [total]
  exact le_congr (absd_congr
    ((blk_at _ _ _ _).eqTrans (slab_sum F _ _ _ _)).eqSymm
    ((blk_at _ _ _ _).eqTrans (slab_sum G _ _ _ _)).eqSymm) (.eqRefl _) total

theorem block_distance (F G : PTm 2) (H L D y z : PTm 1)
    (lines : ∀ h, lt h H ∈ theory M x → ∀ l, lt l D ∈ theory M x →
      le (absd (lineSum F L D h l y) (lineSum G L D h l z)) K ∈ theory M x) :
    le (absd (ap2 (sumF F) ((H*L)*D) y) (ap2 (sumF G) ((H*L)*D) z)) ((H*D)*K) ∈ theory M x := by
  have total := sum_distance (blkB (blkB F)) (blkB (blkB G)) H
    (pairT L (pairT D y)) (pairT L (pairT D z))
    (fun h hh => slab_distance F G L D h y z (lines h hh))
  ipra_derive [total]
  exact le_congr (absd_congr
    ((block_sum F _ _ _).eqTrans (block_sum _ _ _ _)).eqSymm
    ((block_sum G _ _ _).eqTrans (block_sum _ _ _ _)).eqSymm) (mul_assoc _ _ _).eqSymm total

#print axioms slab_distance
#print axioms block_distance

end LeanProofs.IPRA.Analysis.CoordinateLines
