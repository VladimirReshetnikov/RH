import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralBlocks
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalBlockSchur

/-! # Integrality and well-formedness on a grid of square blocks

Use exact cell identities so that both the encoded denominator and
the normal form are preserved. Division with remainder recovers the
block and its local indices from an arbitrary cell. -/

set_option autoImplicit false

namespace LeanProofs.IPRA.Analysis.RationalIntegralBlocks

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalBlockSchur (blk subst_blk blk_at)
open RationalDeterminantPrimeIntegral (integerMatrix integerRow subst_integerMatrix)
open RationalKroneckerProduct (kron_lt_mul kron_quo_lt lt_factor_right)
open RationalMatrixAlgebra
open RationalNormalForm (subst_wellFormed)
open RationalSupMetric (denominatorOf subst_denominatorOf)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A u v h i j x y : PTm n}

private theorem position (hi : Γ ⊢[PRAAx] lt i u) (hx : Γ ⊢[PRAAx] lt x h) :
    Γ ⊢[PRAAx] lt (i*h+x) (u*h) :=
  lt_congr (congrAdd (mul_comm h i) (.eqRefl x)) (.eqRefl _) (kron_lt_mul hi hx)

theorem integer_blk (ha : Γ ⊢[PRAAx] integerRect A (u*h) (v*h))
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] integerMatrix (blk A i j h) h := by
  unfold integerMatrix integerRow
  ipra_enter [hx,hy] with [ha,hi,hj] using [subst_integerRect,subst_cell,subst_denominatorOf,subst_blk]
  exact (denominatorOf_congr (blk_at _ _ _ _ _ _ hx hy)).eqTrans
    (integer_at ha (position hi hx) (position hj hy))

theorem wf_blk (ha : Γ ⊢[PRAAx] wellFormedRect A (u*h) (v*h))
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] wellFormedRect (blk A i j h) h h := by
  unfold wellFormedRect wellFormedRow
  ipra_enter [hx,hy] with [ha,hi,hj] using [subst_wellFormedRect,subst_cell,subst_wellFormed,subst_blk]
  exact wellFormed_congr (blk_at _ _ _ _ _ _ hx hy)
    (wellFormedRect_at ha (position hi hx) (position hj hy))

def integerBlocks (A u v h : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift u) ⟶
    .all (lt (var 0) (Syn.shift (Syn.shift v)) ⟶
      integerMatrix (blk (Syn.shift (Syn.shift A)) (var 1) (var 0) (Syn.shift (Syn.shift h)))
        (Syn.shift (Syn.shift h))))

ipra_subst integerBlocks [Syn.shift_subst,Syn.subst_shift,subst_integerMatrix,subst_blk]

theorem integerBlocks_at (all : Γ ⊢[PRAAx] integerBlocks A u v h)
    (hi : Γ ⊢[PRAAx] lt i u) (hj : Γ ⊢[PRAAx] lt j v) :
    Γ ⊢[PRAAx] integerMatrix (blk A i j h) h := by
  have row := all.allE i
  simp only [Fm.subst_all,Fm.subst_imp,subst_lt,subst_integerMatrix,subst_blk,Syn.subst_var,
    subst_up_shift,Syn.inst_zero,Syn.subst_inst_shift] at row
  ipra_elim (row.impE hi) at j with [hj] using [subst_integerMatrix,subst_blk]

private theorem recover_entry (all : Γ ⊢[PRAAx] integerBlocks A u v h)
    (hx : Γ ⊢[PRAAx] lt x (u*h)) (hy : Γ ⊢[PRAAx] lt y (v*h)) :
    Γ ⊢[PRAAx] denominatorOf (cell A x y) ≐ one := by
  have pos := lt_factor_right hx
  have dx := div_mod_at (x := x) pos
  have dy := div_mod_at (x := y) pos
  have px := dx.andE₁.eqTrans (congrAdd (mul_comm h (quo x h)) (.eqRefl _))
  have py := dy.andE₁.eqTrans (congrAdd (mul_comm h (quo y h)) (.eqRefl _))
  have eq := (cell_congr (.eqRefl A) px py).eqTrans
    (blk_at A (quo x h) (quo y h) h _ _ dx.andE₂ dy.andE₂).eqSymm
  have block := integerBlocks_at all (kron_quo_lt hx) (kron_quo_lt hy)
  exact (denominatorOf_congr eq).eqTrans (integer_at block dx.andE₂ dy.andE₂)

theorem integer_of_blocks (A u v h : PTm n) (all : Γ ⊢[PRAAx] integerBlocks A u v h) :
    Γ ⊢[PRAAx] integerRect A (u*h) (v*h) := by
  unfold integerRect integerRow
  ipra_enter [hx,hy] with [all] using [subst_integerBlocks,subst_cell,subst_denominatorOf]
  exact recover_entry all hx hy

#print axioms integer_blk
#print axioms wf_blk
#print axioms integer_of_blocks

end LeanProofs.IPRA.Analysis.RationalIntegralBlocks
