import IPRADerivations.Analysis.LinearAlgebra.Gram.SpreadProjectorProduct
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianFixedColumns
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianIntegerCells
import IPRADerivations.Core.Chain

/-! # Passing between two lists of generators

When A consists of linear combinations of the columns of B, every
column fixed by projection onto A is fixed by projection onto B.
For integer combinations, integrality on B implies integrality on A. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianColumnTransfer

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianFixedColumns (fixed_product)
open GaussianIntegerCells (integerRect integerRect_of_same integerRect_rightMap)
open GaussianRationalRightMapRank (rightMap)
open GaussianRationalRowElimination (shape)
open SpreadMatrixTrace (same pre chain flip assoc)
open SpreadNeighborTraceReduction (presented preserves solver)
open SpreadProjectorSize (onto)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A B T X m r s k : PTm n}

theorem integer_image (h : Γ ⊢[PRAAx] same A (rightMap B T m s r) m r)
    (t : Γ ⊢[PRAAx] integerRect T s r) (x : Γ ⊢[PRAAx] integerRect (rightMap X B k m s) k s) :
    Γ ⊢[PRAAx] integerRect (rightMap X A k m r) k r :=
  integerRect_of_same (chain (pre X k h) (flip (assoc X B T k m s r))) (integerRect_rightMap x t)

theorem fixed_image (h : Γ ⊢[PRAAx] same A (rightMap B T m s r) m r)
    (b : Γ ⊢[PRAAx] shape B m s)
    (x : Γ ⊢[PRAAx] same (rightMap (onto A m r) X m m k) X m k) :
    Γ ⊢[PRAAx] same (rightMap (onto B m s) X m m k) X m k := by
  let P := onto B m s
  have a : Γ ⊢[PRAAx] same (rightMap P A m m r) A m r :=
    ipra_chain chain with flip [pre P m h,preserves T r b,← h]
  have e := presented (Γ := Γ) A m r
  have f := ipra_chain chain with flip [pre P m e,fixed_product (solver A m r) m a,← e]
  exact ipra_chain chain with flip [← pre P m x,fixed_product X k f,x]

#print axioms integer_image
#print axioms fixed_image

end LeanProofs.IPRA.Analysis.GaussianColumnTransfer
