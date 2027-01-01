import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixOperations

/-! # Linear combinations of fixed columns

If P fixes the columns of A, it also fixes their scalar multiples
and all combinations given by a rectangular matrix. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.GaussianFixedColumns

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.GRH
open GaussianRationalRightMapRank (rightMap)
open SpreadCodedMatrixAlgebra (matScale matScale_congr rightMap_scale_right)
open SpreadMatrixTrace (same chain flip assoc post)

variable {n : ℕ} {Γ : List (Fm PTm n)} {P A k m : PTm n}

theorem fixed_scale (c : PTm n) (h : Γ ⊢[PRAAx] same (rightMap P A k k m) A k m) :
    Γ ⊢[PRAAx] same (rightMap P (matScale c A k m) k k m) (matScale c A k m) k m :=
  chain (rightMap_scale_right c P A k k m) (matScale_congr (.eqRefl c) h)

theorem fixed_product (Z N : PTm n) (h : Γ ⊢[PRAAx] same (rightMap P A k k m) A k m) :
    let X := rightMap A Z k m N
    Γ ⊢[PRAAx] same (rightMap P X k k N) X k N :=
  chain (flip (assoc P A Z k k m N)) (post Z N h)

#print axioms fixed_scale
#print axioms fixed_product

end LeanProofs.IPRA.Analysis.GaussianFixedColumns
