import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations
import IPRADerivations.Core.Chain

/-! # Scaling and composing Gaussian intertwiners

All equalities of the two products are equalities of their codes.
No canonicality assumptions on their factors are needed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianMatrixIntertwiner

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalRightMapRank (rightMap subst_rightMap)
open SpreadCodedMatrixAlgebra (matScale rightMap_scale_left rightMap_scale_right)
open SpreadMatrixTrace (subst_same chain flip assoc right_map_code)

variable {n : ℕ} {Γ : List (Fm PTm n)} {X Y Z J P m k r : PTm n}

theorem scale (s : PTm n) (h : Γ ⊢[PRAAx] rightMap J X k m m ≐ rightMap Y J k k m) :
    Γ ⊢[PRAAx] rightMap (matScale s J k m) X k m m ≐ rightMap Y (matScale s J k m) k k m := by
  apply right_map_code
  refine chain (rightMap_scale_left s J X k m m) ?_
  ipra_rw [h] using [subst_same,SpreadCodedMatrixAlgebra.subst_matScale]
  exact flip (rightMap_scale_right s Y J k k m)

theorem compose (h : Γ ⊢[PRAAx] rightMap J X k m m ≐ rightMap Y J k k m)
    (g : Γ ⊢[PRAAx] rightMap P Y r k k ≐ rightMap Z P r r k) :
    Γ ⊢[PRAAx] rightMap (rightMap P J r k m) X r m m ≐ rightMap Z (rightMap P J r k m) r r m := by
  apply right_map_code
  refine chain (assoc P J X r k m m) ?_
  ipra_rw [h] using [subst_same,subst_rightMap]
  refine chain (flip (assoc P Y J r k k m)) ?_
  ipra_rw [g] using [subst_same,subst_rightMap]
  exact assoc Z P J r r k m

#print axioms scale
#print axioms compose

end LeanProofs.IPRA.Analysis.GaussianMatrixIntertwiner
