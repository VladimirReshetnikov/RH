import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalGridWitnessRead
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalLatticeList

/-! # Agreement of arrays represented by equal column lists -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalGrid

open_ipra
open RationalBlockSchur (blk subst_blk matEq_of_blk)
open RationalCosetCode (Family)
open RationalKroneckerProduct (kron_lt_mul)
open RationalLatticeBox (same subst_same)
open RationalMatrixAlgebra
open RationalStarAlgebraTraceForm (regRep_congr_matEq)

variable {n : ℕ} {Γ : List (Fm PTm n)} {N h x y i j : PTm n}

private theorem same_block (F : Family) (E L : PTm n)
    (eq : Γ ⊢[PRAAx] same F.points (N*N) x y h)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] matEq (blk (array F E L N h x) i j h) (blk (array F E L N h y) i j h) h h := by
  have point : Γ ⊢[PRAAx] matEq (inst2 F.points (N*i+j) x) (inst2 F.points (N*i+j) y) h one := by
    ipra_elim eq at (N*i+j) with [kron_lt_mul hi hj] using [same,subst_matEq,subst_inst2]
  exact matEq_trans (array_at F E L h x hi hj)
    (matEq_trans (matMul_congr_right L h h h (regRep_congr_matEq point))
      (matEq_symm (array_at F E L h y hi hj)))

theorem array_same (F : Family) (E L : PTm n) (eq : Γ ⊢[PRAAx] same F.points (N*N) x y h) :
    Γ ⊢[PRAAx] matEq (array F E L N h x) (array F E L N h y) (N*h) (N*h) := by
  apply matEq_of_blk
  ipra_enter [hi,hj] with [eq] using [subst_array,subst_same,subst_matEq,subst_blk]
  exact same_block F _ _ eq hi hj

#print axioms array_same

end LeanProofs.IPRA.Analysis.RationalGrid
