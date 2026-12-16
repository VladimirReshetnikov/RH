import IPRADerivations.Core.SpecializeTactic
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDisjointProduct

/-! # Row support under a block diagonal metric -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace LeanProofs.IPRA.Analysis.RationalRowClass

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalBlockTriangular (zeroMat zeroMat_at subst_zeroMat matMul_zero_left matMul_zero_right)
open RationalDivision (rationalEq_refl rationalEq_trans rationalEq_symm rationalEq_of_eq)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalMatrixAlgebra

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {A B G H M N K i j k a b x : PTm n}

variable {c : PTm 2}

/-- The program c assigns each coordinate a class. -/
def blockDiagonal (c : PTm 2) (x G M : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift M)) ⟶
      neg (inst2 c (var 1) (Syn.shift (Syn.shift x)) ≐ inst2 c (var 0) (Syn.shift (Syn.shift x))) ⟶
        rationalEq (cell (Syn.shift (Syn.shift G)) (var 1) (var 0)) scalarZero))

def supported (c : PTm 2) (x a A M N : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ neg (inst2 c (var 0) (Syn.shift x) ≐ Syn.shift a) ⟶
    Fm.all (lt (var 0) (Syn.shift (Syn.shift N)) ⟶
      rationalEq (cell (Syn.shift (Syn.shift A)) (var 1) (var 0)) scalarZero))

ipra_subst blockDiagonal [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_rationalEq,subst_scalarZero]
ipra_subst supported [Syn.subst_shift,Syn.shift_subst,subst_cell,subst_rationalEq,subst_scalarZero]

theorem block_at (g : Γ ⊢[PRAAx] blockDiagonal c x G M)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j M)
    (ne : Γ ⊢[PRAAx] neg (inst2 c i x ≐ inst2 c j x)) :
    Γ ⊢[PRAAx] rationalEq (cell G i j) scalarZero := by
  ipra_specialize g at i as row with [hi] using [Syn.subst_shift,Syn.shift_subst,blockDiagonal,subst_cell,subst_rationalEq,subst_scalarZero]
  ipra_elim row at j with [hj,ne] using [Syn.subst_subst,Syn.inst_succ,Syn.subst_id,subst_cell,subst_rationalEq,subst_scalarZero]

theorem zero_at (s : Γ ⊢[PRAAx] supported c x a A M N)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N)
    (ne : Γ ⊢[PRAAx] neg (inst2 c i x ≐ a)) :
    Γ ⊢[PRAAx] rationalEq (cell A i j) scalarZero := by
  ipra_specialize s at i as row with [hi,ne] using [Syn.subst_shift,Syn.shift_subst,supported,subst_cell,subst_rationalEq,subst_scalarZero]
  ipra_elim row at j with [hj] using [Syn.subst_subst,Syn.inst_succ,Syn.subst_id,subst_cell,subst_rationalEq,subst_scalarZero]

theorem supported_mul (g : Γ ⊢[PRAAx] blockDiagonal c x G M)
    (s : Γ ⊢[PRAAx] supported c x a A M N) :
    Γ ⊢[PRAAx] supported c x a (matMul G A M M N) M N := by
  unfold supported
  ipra_enter [hi,ne,hj] with [g,s] using [subst_blockDiagonal,subst_supported,subst_cell,
    subst_rationalEq,subst_scalarZero,subst_matMul]
  refine product_zero ?_ hi hj
  unfold disjoint
  ipra_enter [hk] with [g,s,hi,ne,hj] using [subst_blockDiagonal,subst_supported,subst_cell,
    subst_rationalEq,subst_scalarZero]
  ipra_scope k sh Δ
  ipra_rcases eq_or_ne (inst2 c k (sh (Syn.shift (Syn.shift x)))) (sh (Syn.shift (Syn.shift a)))
    as same | diff with [g,s,hi,ne,hj,hk]
  · exact .orI₁ (block_at g hi hk (.impI (ne.wk.impE (Prf.hyp0.eqTrans same.wk))))
  exact .orI₂ (zero_at s hk hj diff)

#print axioms supported_mul

end LeanProofs.IPRA.Analysis.RationalRowClass
