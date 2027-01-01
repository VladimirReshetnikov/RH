import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIntegerCells
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianProjectedColumn

/-! # An integral intertwiner preserves a common denominator

Suppose P J = J Q and J is integral. If multiplying Q Y by c
clears its denominators, the same c works for P applied to J Y.
An additional integral factor in the input costs nothing. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianIntegerCells

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianIntegerCell (isIntCell)
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra (matScale matScale_congr matScale_comm rightMap_scale_right)
open SpreadMatrixTrace (same subst_same chain flip assoc pre post)

variable {n : ℕ} {Γ : List (Fm PTm n)} {m k b J P Q X Y c s : PTm n}

theorem intertwined_scale (comm : Γ ⊢[PRAAx] rightMap P J m m k ≐ rightMap J Q m k k)
    (h : Γ ⊢[PRAAx] same X (rightMap J Y m k b) m b) (c : PTm n) :
    Γ ⊢[PRAAx] same (matScale c (rightMap P X m m b) m b)
      (rightMap J (matScale c (rightMap Q Y k k b) k b) m k b) m b := by
  refine chain (matScale_congr (.eqRefl c) ?_) (flip (rightMap_scale_right _ _ _ _ _ _))
  refine chain (pre P m h) (chain (flip (assoc _ _ _ _ _ _ _)) ?_)
  ipra_rw [comm] using [subst_same,subst_rightMap]
  exact assoc _ _ _ _ _ _ _

theorem integral_intertwiner (comm : Γ ⊢[PRAAx] rightMap P J m m k ≐ rightMap J Q m k k)
    (hj : Γ ⊢[PRAAx] integerRect J m k) (h : Γ ⊢[PRAAx] same X (rightMap J Y m k b) m b)
    (hy : Γ ⊢[PRAAx] integerRect (matScale c (rightMap Q Y k k b) k b) k b) :
    Γ ⊢[PRAAx] integerRect (matScale c (rightMap P X m m b) m b) m b :=
  integerRect_of_same (intertwined_scale comm h c) (integerRect_rightMap hj hy)

theorem integral_intertwiner_scaled (comm : Γ ⊢[PRAAx] rightMap P J m m k ≐ rightMap J Q m k k)
    (hj : Γ ⊢[PRAAx] integerRect J m k) (hs : Γ ⊢[PRAAx] isIntCell s)
    (h : Γ ⊢[PRAAx] same X (matScale s (rightMap J Y m k b) m b) m b)
    (hy : Γ ⊢[PRAAx] integerRect (matScale c (rightMap Q Y k k b) k b) k b) :
    Γ ⊢[PRAAx] integerRect (matScale c (rightMap P X m m b) m b) m b := by
  refine integral_intertwiner comm hj (chain h (flip (rightMap_scale_right _ _ _ _ _ _))) ?_
  refine integerRect_of_same ?_ (integerRect_matScale hs hy)
  exact chain (matScale_congr (.eqRefl c) (rightMap_scale_right _ _ _ _ _ _))
    (matScale_comm _ _ _ _ _)

#print axioms intertwined_scale
#print axioms integral_intertwiner
#print axioms integral_intertwiner_scaled

end LeanProofs.IPRA.Analysis.GaussianIntegerCells
