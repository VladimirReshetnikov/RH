import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect
import IPRADerivations.Core.SpecializeTactic

/-! # Entrywise tests on a grid of square blocks

The quotient of a coordinate by the block size selects its block and
the remainder selects its position inside that block. A valid coordinate
already forces the block size to be positive, so empty grids are allowed. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalBlockSchur

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalDeterminantPrimeIntegral (integral subst_integral)
open RationalKroneckerProduct (lt_factor_right kron_quo_lt)
open RationalLocalDefect (integralRect_subMat)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)} {p X m N i j : PTm n}

def allBlocksIntegral (p X m N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      integralRect (Syn.shift (Syn.shift p))
        (blk (Syn.shift (Syn.shift X)) (var 1) (var 0) (Syn.shift (Syn.shift m)))
        (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m))))

ipra_subst allBlocksIntegral [Syn.subst_shift,Syn.shift_subst,subst_integralRect,subst_blk]

theorem allBlocksIntegral_at (h : Γ ⊢[PRAAx] allBlocksIntegral p X m N)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] integralRect p (blk X i j m) m m := by
  ipra_specialize h at i as row with [hi] using
    [allBlocksIntegral,Syn.subst_shift,Syn.shift_subst,subst_integralRect,subst_blk]
  ipra_elim row at j with [hj] using
    [Syn.subst_subst,Syn.inst_succ,Syn.subst_id,subst_integralRect,subst_blk]

theorem blocks_of_integralRect (h : Γ ⊢[PRAAx] integralRect p X (N*m) (N*m)) :
    Γ ⊢[PRAAx] allBlocksIntegral p X m N := by
  unfold allBlocksIntegral
  ipra_enter [hi,hj] with [h] using [subst_integralRect,subst_blk]
  exact integralRect_subMat _ _ _ _ _ _ _ _
    (le_congr (succ_mul _ _) (.eqRefl _) (mul_le_mul_right _ hi))
    (le_congr (succ_mul _ _) (.eqRefl _) (mul_le_mul_right _ hj)) h

theorem integral_of_blocks (h : Γ ⊢[PRAAx] allBlocksIntegral p X m N)
    (hi : Γ ⊢[PRAAx] lt i (N*m)) (hj : Γ ⊢[PRAAx] lt j (N*m)) :
    Γ ⊢[PRAAx] integral p (cell X i j) := by
  have hm := lt_factor_right hi
  have di := div_mod_at (x := i) hm
  have dj := div_mod_at (x := j) hm
  have bi := di.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have bj := dj.andE₁.eqTrans (congrAdd (mul_comm _ _) (.eqRefl _))
  have block := allBlocksIntegral_at h (kron_quo_lt hi) (kron_quo_lt hj)
  have pos := (cell_congr (.eqRefl X) bi bj).eqTrans
    (blk_at _ _ _ _ _ _ di.andE₂ dj.andE₂).eqSymm
  exact integral_congr (.eqRefl _) pos.eqSymm (integralRect_at block di.andE₂ dj.andE₂)

theorem integralRect_of_blocks (h : Γ ⊢[PRAAx] allBlocksIntegral p X m N) :
    Γ ⊢[PRAAx] integralRect p X (N*m) (N*m) := by
  unfold integralRect integralRectRow
  ipra_enter [hi,hj] with [h] using [subst_allBlocksIntegral,subst_integral,subst_cell]
  exact integral_of_blocks h hi hj

theorem integralRect_iff_blocks (p X m N : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (integralRect p X (N*m) (N*m)) (allBlocksIntegral p X m N) :=
  .iffI (.impI (blocks_of_integralRect Prf.hyp0)) (.impI (integralRect_of_blocks Prf.hyp0))

theorem matEq_iff_blocks (X Y u v m : PTm n) :
    Γ ⊢[PRAAx] Fm.iff (matEq X Y (u*m) (v*m))
      (.all (lt (var 0) (Syn.shift u) ⟶
        .all (lt (var 0) (Syn.shift (Syn.shift v)) ⟶
          matEq (blk (Syn.shift (Syn.shift X)) (var 1) (var 0) (Syn.shift (Syn.shift m)))
            (blk (Syn.shift (Syn.shift Y)) (var 1) (var 0) (Syn.shift (Syn.shift m)))
            (Syn.shift (Syn.shift m)) (Syn.shift (Syn.shift m))))) := by
  refine .iffI ?_ (.impI (matEq_of_blk _ _ _ _ _ Prf.hyp0))
  ipra_enter [h,hi,hj] using [subst_matEq,subst_blk]
  exact blk_congr_matEq h hi hj

#print axioms integralRect_iff_blocks
#print axioms matEq_iff_blocks

end LeanProofs.IPRA.Analysis.RationalBlockSchur
