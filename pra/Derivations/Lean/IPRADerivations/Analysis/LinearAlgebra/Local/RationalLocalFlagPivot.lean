import IPRADerivations.Core.LogicTactics
import IPRADerivations.Core.RewriteTactics
import IPRADerivations.Core.OrderTactics
import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalDefect
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalTriangularDeterminant
import IPRADerivations.Foundations.BoundedInductTactic

/-! # One integral row pivot preserving an upper triangular prefix

A local Smith operation on one column of the remaining rectangle
concentrates it in the first available row. No column operation on
the original matrix is required. -/

set_option autoImplicit false
set_option maxHeartbeats 1050000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.Analysis.RationalLocalFlag

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open LeanProofs.IPRA.AnalyticNumberTheory.Fermat (subst_prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalBlockMatrices
open RationalBlockTriangular
open RationalDivision (rationalEq_of_eq rationalEq_symm rationalEq_trans)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalLocalDefect (matEq_identityMat_blockDiag matEq_vcat_subMat
  matMul_subMat_cols ratSmithL_mul_bot_zero)
open RationalLocalInversion (ratSmithL ratSmithLinv subst_ratSmithL subst_ratSmithLinv
  rat_local_smith_unimodular_left)
open RationalMatrixAlgebra
open RationalTriangularDeterminant (upperTriangularRow subst_upperTriangularRow)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p A V W m k r j d : PTm n}

def reduced (A m k : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift m) ⟶ upperTriangularRow (Syn.shift A) (Syn.shift k) (var 0))

ipra_subst reduced [subst_upperTriangularRow,Syn.subst_shift,Syn.shift_subst]

theorem reduced_at (h : Γ ⊢[PRAAx] reduced A m k) (hr : Γ ⊢[PRAAx] lt r m)
    (hj : Γ ⊢[PRAAx] lt j k) (hjr : Γ ⊢[PRAAx] lt j r) :
    Γ ⊢[PRAAx] rationalEq (cell A r j) scalarZero := by
  have row : Γ ⊢[PRAAx] upperTriangularRow A k r := by
    ipra_elim h at r with [hr] using [reduced,subst_upperTriangularRow]
  ipra_elim row at j with [hj,hjr] using [upperTriangularRow,subst_rationalEq,subst_cell,subst_scalarZero]

theorem reduced_congr {B : PTm n} (e : Γ ⊢[PRAAx] matEq A B m m)
    (h : Γ ⊢[PRAAx] reduced B m k) : Γ ⊢[PRAAx] reduced A m k := by
  unfold reduced upperTriangularRow
  ipra_enter [hr,hj,hjr] with [e,h] using [subst_matEq,subst_reduced,subst_rationalEq,subst_cell,subst_scalarZero]
  exact rationalEq_trans (matEq_at e hr (lt_of_lt_of_le hjr (le_of_lt hr))) (reduced_at h hr hj hjr)

def lower (A k d : PTm n) := subMat A k zero d (k+d)

def strip (Y j m : PTm n) := subMat Y zero j m one

def left (p A k d : PTm n) :=
  blockDiagMat (identityMat k) (ratSmithL p (strip (lower A k d) k d) d one) k d

def right (p A k d : PTm n) :=
  blockDiagMat (identityMat k) (ratSmithLinv p (strip (lower A k d) k d) d one) k d

ipra_subst lower [subst_subMat]
ipra_subst strip [subst_subMat]
ipra_subst left [subst_blockDiagMat,subst_identityMat,subst_ratSmithL,subst_strip,subst_lower]
ipra_subst right [subst_blockDiagMat,subst_identityMat,subst_ratSmithLinv,subst_strip,subst_lower]

theorem unimodular_pad (k : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] unimodular p V W d) :
    Γ ⊢[PRAAx] unimodular p (blockDiagMat (identityMat k) V k d)
      (blockDiagMat (identityMat k) W k d) (k+d) := by
  have I := integralRect_identityMat p k hp
  have id := matMul_id_left (Γ := Γ) (identityMat k) k k
  have eq := matEq_symm (matEq_identityMat_blockDiag (Γ := Γ) k d)
  exact .andI (integralRect_blockDiagMat _ _ _ _ _ hp I h.andE₁)
    (.andI (integralRect_blockDiagMat _ _ _ _ _ hp I h.andE₂.andE₁)
      (.andI (matEq_trans (blockDiagMat_mul _ _ _ _ _ _)
        (matEq_trans (matEq_blockDiagMat id h.andE₂.andE₂.andE₁) eq))
        (matEq_trans (blockDiagMat_mul _ _ _ _ _ _)
          (matEq_trans (matEq_blockDiagMat id h.andE₂.andE₂.andE₂) eq))))

theorem pivot_unit (A k d : PTm n) (hp : Γ ⊢[PRAAx] prime p) :
    Γ ⊢[PRAAx] unimodular p (left p A k d) (right p A k d) (k+d) :=
  unimodular_pad k hp (rat_local_smith_unimodular_left _ _ _ _ hp)

private theorem split (A k d V : PTm n) :
    Γ ⊢[PRAAx] matEq
      (matMul (blockDiagMat (identityMat k) V k d) A (k+d) (k+d) (k+d))
      (vcatMat (matMul (identityMat k) (subMat A zero zero k (k+d)) k k (k+d))
        (matMul V (lower A k d) d d (k+d)) k d (k+d)) (k+d) (k+d) :=
  matEq_trans (matMul_congr_right _ _ _ _ (matEq_vcat_subMat A k d _))
    (matMul_blockDiag_vcat _ _ _ _ _ _ _)

theorem row_before (A d V : PTm n)
    (hr : Γ ⊢[PRAAx] lt r k) (hj : Γ ⊢[PRAAx] lt j (k+d)) :
    Γ ⊢[PRAAx] rationalEq (cell
      (matMul (blockDiagMat (identityMat k) V k d) A (k+d) (k+d) (k+d)) r j)
      (cell A r j) := by
  have sr := lt_of_lt_of_le hr (le_add_right _ d)
  refine rationalEq_trans (matEq_at (split A k d V) sr hj) ?_
  refine rationalEq_trans (rationalEq_of_eq (vcatMat_top _ _ _ _ _ _ _ hr hj)) ?_
  refine rationalEq_trans (matEq_at (matMul_id_left _ _ _) hr hj) ?_
  exact rationalEq_of_eq ((subMat_at _ _ _ _ _ _ _ hr hj).eqTrans
    (cell_congr (.eqRefl A) (zero_add _) (zero_add _)))

theorem row_after (A V : PTm n) (hr : Γ ⊢[PRAAx] lt r (k+d))
    (hj : Γ ⊢[PRAAx] lt j (k+d)) (late : Γ ⊢[PRAAx] le k r) :
    Γ ⊢[PRAAx] rationalEq (cell
      (matMul (blockDiagMat (identityMat k) V k d) A (k+d) (k+d) (k+d)) r j)
      (cell (matMul V (strip (lower A k d) j d) d d one) (monus r k) zero) := by
  have t : Γ ⊢[PRAAx] lt (monus r k) d := by ipra_le! with [hr,eq_add_of_le late] using [lt]
  have w : Γ ⊢[PRAAx] le (j+one) (k+d) := by ipra_le! with [hj] using [lt]
  have h₀ : Γ ⊢[PRAAx] lt zero one := le_refl _
  refine rationalEq_trans (matEq_at (split A k d V) hr hj) ?_
  refine rationalEq_trans (rationalEq_of_eq (vcatMat_bot _ _ _ _ _ _ _ late hr hj)) ?_
  have h := matEq_at (matMul_subMat_cols V (lower A k d) d d j one _ w) t h₀
  refine rationalEq_symm (rationalEq_trans h ?_)
  exact rationalEq_of_eq ((subMat_at _ _ _ _ _ _ _ t h₀).eqTrans
    (cell_congr (.eqRefl _) (zero_add _) (add_zero _)))

private theorem earlier (h : Γ ⊢[PRAAx] reduced A (k+d) k)
    (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] matEq (strip (lower A k d) j d) (zeroMat d one) d one := by
  unfold matEq matEqRow
  ipra_enter [hr,hc] with [h,hj] using [subst_reduced,subst_zeroMat,subst_strip,subst_lower,
    subst_cell,subst_rationalEq]
  ipra_scope [_,_] _ Δ shifting [A,k,d,j]
  have eq := le_antisymm (Common.le_of_lt_succ hc) (zero_le _)
  have jr := lt_of_lt_of_le hj (le_add_right _ (var 1))
  have rk : Δ ⊢[PRAAx] lt (k'+var 1) (k'+d') := le_congr (add_succ _ _) (.eqRefl _) (add_le_add_left _ hr)
  have jd := lt_of_lt_of_le hj (le_add_right _ d')
  have e := (subMat_at (Γ := Δ) (lower A' k' d') zero j' d' one _ _ hr hc).eqTrans
    ((cell_congr (.eqRefl _) (zero_add _) ((congrAdd (.eqRefl j') eq).eqTrans
      (add_zero _))).eqTrans ((subMat_at A' k' zero d' _ _ _ hr jd).eqTrans
        (cell_congr (.eqRefl _) (.eqRefl _) (zero_add _))))
  exact rationalEq_congr e.eqSymm (zeroMat_at _ _ _ _ hr hc).eqSymm (reduced_at h rk hj jr)

private theorem current (X : PTm n) (hp : Γ ⊢[PRAAx] prime p)
    (hi : Γ ⊢[PRAAx] lt r (one+d)) (hs : Γ ⊢[PRAAx] le one r) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (ratSmithL p X (one+d) one) X
      (one+d) (one+d) one) r zero) scalarZero := by
  have cut : Γ ⊢[PRAAx] lt (monus r one) d := by ipra_le! with [hi,eq_add_of_le hs] using [lt]
  have h₀ : Γ ⊢[PRAAx] lt zero one := le_refl _
  have e := matEq_at (ratSmithL_mul_bot_zero p X one d hp) cut h₀
  exact rationalEq_congr ((subMat_at _ _ _ _ _ _ _ cut h₀).eqTrans
    (cell_congr (.eqRefl _) (eq_add_of_le hs).eqSymm (zero_add _)))
    (zeroMat_at _ _ _ _ cut h₀) e

private theorem next_cell (hp : Γ ⊢[PRAAx] prime p)
    (h : Γ ⊢[PRAAx] reduced A (k+(one+d)) k)
    (hr : Γ ⊢[PRAAx] lt r (k+(one+d))) (hj : Γ ⊢[PRAAx] lt j (succ k))
    (hjr : Γ ⊢[PRAAx] lt j r) :
    let m := k+(one+d)
    Γ ⊢[PRAAx] rationalEq (cell (matMul (left p A k (one+d)) A m m m) r j) scalarZero := by
  intro m
  have jm := lt_of_lt_of_le hjr (le_of_lt hr)
  ipra_cases lt_or_le r k as [early,late] with [jm,h,hp,hr,hj,hjr]
  · exact rationalEq_trans (row_before A (one+d) _ early jm)
      (reduced_at h hr (lt_of_lt_of_le hjr (le_of_lt early)) hjr)
  have t : le k r :: Γ ⊢[PRAAx] lt (monus r k) (one+d) := by ipra_le! with [hr,eq_add_of_le late] using [lt]
  refine rationalEq_trans (row_after A _ hr jm late) ?_
  ipra_cases lt_or_eq_of_le (Common.le_of_lt_succ hj) as [before,atRow] with [t,h,hp,hjr,late]
  · have eq := matEq_trans (matMul_congr_right (ratSmithL p (strip (lower A k (one+d)) k (one+d)) (one+d) one) (one+d) _ _ (earlier h before))
      (matMul_zero_right _ _ _ _)
    exact rationalEq_trans (matEq_at eq t (le_refl one)) (rationalEq_of_eq (zeroMat_at _ _ _ _ t (le_refl one)))
  have low : (j ≐ k) :: le k r :: Γ ⊢[PRAAx] le one (monus r k) := by ipra_le! with [hjr,atRow,eq_add_of_le late] using [lt]
  ipra_rw [atRow] using [subst_rationalEq,subst_cell,subst_matMul,subst_strip]
  exact current _ hp t low

theorem pivot_reduced (hp : Γ ⊢[PRAAx] prime p) (h : Γ ⊢[PRAAx] reduced A (k+(one+d)) k) :
    let m := k+(one+d)
    Γ ⊢[PRAAx] reduced (matMul (left p A k (one+d)) A m m m) m (succ k) := by
  intro m
  unfold reduced upperTriangularRow
  ipra_enter [hr,hj,hjr] with [hp,h] using [m,subst_reduced,subst_prime,subst_rationalEq,
    subst_cell,subst_scalarZero,subst_matMul,subst_left]
  exact next_cell hp h hr hj hjr

#print axioms pivot_unit
#print axioms pivot_reduced

end LeanProofs.IPRA.Analysis.RationalLocalFlag
