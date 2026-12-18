import IPRADerivations.Analysis.LinearAlgebra.Local.RationalLocalInversion
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalFullRankSolver
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianRationalTransposeRank
import IPRADerivations.Analysis.LinearAlgebra.Determinants.RationalFullRank

/-! # Local weights for a linear system

An integral multiple of a left inverse and a separately weighted
right hand side suffice. For an integral square system one can charge
the last invariant factor, even when the determinant is a nonunit. -/

set_option autoImplicit false
set_option maxHeartbeats 310000

namespace LeanProofs.IPRA.Analysis.RationalLocalInversion

open_ipra
open LeanProofs.IPRA.AnalyticNumberTheory.Primes (prime)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalAlgebra (multiply_commutative)
open RationalArgmin (rationalEq)
open RationalArithmetic (multiply)
open RationalDivision (divide multiply_divide_cancel rationalEq_refl rationalEq_trans
  rationalEq_symm rationalEq_recode rationalEq_of_eq)
open RationalFullRankSolver (solve subst_solve full subst_full)
open RationalGaussianEmbedding (embed_congr embed_eq_iff)
open RationalLocalSmith (smithS subst_smithS local_smith_square_nonzero_iff)
open RationalMatrixAlgebra (matEq matEqRow matMul identityMat matEq_symm matEq_trans
  subst_matMul matMul_cell matMul_cell_embedding
  matMul_assoc matMul_congr_left matMul_congr_right matMul_id_left
  integralRect integralRect_congr_matEq integralRect_matMul)
open RationalPrimeValuation (nonzero subst_nonzero value)
open RationalScalarDeterminantGaussianEmbedding (determinant)

variable {n : ℕ} {Γ : List (Fm PTm n)} {p q s w A B X Y m k : PTm n}

/-- The first `k` columns of the computed solution suffice when
only those columns of the right hand side have a local bound. -/
theorem solve_prefix (A : PTm n) (hk : Γ ⊢[PRAAx] le k m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] matEq (matMul B (solve B A m) m m k) A m k := by
  have h : Γ ⊢[PRAAx] full B m :=
    GaussianRationalTransposeRank.embedded B m (RationalFullRank.full_of_nonzero _ _ nz)
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [h,hk] using [subst_full,subst_matMul,subst_solve]
  ipra_scope [i,j] sh Δ shifting [A,B,m,k]
  have hj' := le_trans hj hk
  have e := (matMul_cell B' (solve B' A' m') m' m' k' i j hi hj).eqTrans
    (matMul_cell B' (solve B' A' m') m' m' m' i j hi hj').eqSymm
  exact (embed_eq_iff _ _).iffMp ((embed_congr e).eqTrans
    ((matMul_cell_embedding _ _ _ _ _ _ _ hi hj').eqTrans
      ((GaussianRationalMatrixFiniteSums.product_lookup _ _ _ _ _ hi hj').eqSymm.eqTrans
        (RationalFullRankSolver.equation B' A' m' i j h hi hj').eqSymm)))

theorem scaled_solve (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] matEq (matMul B X m m k) A m k)
    (inv : Γ ⊢[PRAAx] matEq (matMul Y B m m m) (identityMat m) m m)
    (hi : Γ ⊢[PRAAx] integralRect p (scaleMat s Y m m) m m)
    (ha : Γ ⊢[PRAAx] integralRect p (scaleMat w A m k) m k)
    (split : Γ ⊢[PRAAx] rationalEq q (multiply s w)) :
    Γ ⊢[PRAAx] integralRect p (scaleMat q X m k) m k := by
  have sol := matEq_trans (matEq_symm (matMul_id_left X m k))
    (matEq_trans (matMul_congr_left X m m k (matEq_symm inv))
      (matEq_trans (matMul_assoc Y B X m m m k) (matMul_congr_right Y m m k eq)))
  have law := matEq_trans (Γ := Γ) (scaleMat_mul_right s Y (scaleMat w A m k) m m k)
    (matEq_trans (scaleMat_congr_matEq (rationalEq_refl s) (scaleMat_mul_left w Y A m m k))
      (scaleMat_scaleMat _ _ _ _ _))
  exact integralRect_congr_matEq _ _ _ _ _ hp (wellFormedRect_scaleMat _ _ _ _)
    (matEq_trans (scaleMat_congr_matEq split sol) (matEq_symm law))
    (integralRect_matMul _ _ _ _ _ _ hp hi ha)

def lastFactor (p B m : PTm n) := cell (smithS p B m m) (pred m) (pred m)
ipra_subst lastFactor [subst_cell,subst_smithS]

theorem lastFactor_nonzero (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (hb : Γ ⊢[PRAAx] integralRect p B m m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant B m)) :
    Γ ⊢[PRAAx] nonzero (lastFactor p B m) := by
  have h := (local_smith_square_nonzero_iff p B m hp hb).iffMp nz
  have e : Γ ⊢[PRAAx] m ≐ succ (pred m) :=
    .orE (zero_or_succ m) (lt_irrefl zero _ (lt_congr (.eqRefl zero) Prf.hyp0 hm.wk)) Prf.hyp0
  unfold lastFactor
  ipra_elim h at (pred m) with [Common.pred_lt e] using [subst_nonzero,subst_cell]

theorem smith_solve (hp : Γ ⊢[PRAAx] prime p) (hm : Γ ⊢[PRAAx] le one m)
    (eq : Γ ⊢[PRAAx] matEq (matMul B X m m k) A m k)
    (hb : Γ ⊢[PRAAx] integralRect p B m m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant B m))
    (ha : Γ ⊢[PRAAx] integralRect p (scaleMat (divide q (lastFactor p B m)) A m k) m k) :
    Γ ⊢[PRAAx] integralRect p (scaleMat q X m k) m k := by
  have hs := lastFactor_nonzero hp hm hb nz
  exact scaled_solve hp eq (localSmithInv_mul_left p B m hp hb nz)
    (local_smith_inv_annihilator p B m hp hb hm nz) ha
    (rationalEq_symm (rationalEq_trans (rationalEq_of_eq
      ((multiply_commutative _ _).eqTrans (multiply_divide_cancel q _ hs))) (rationalEq_recode q)))

theorem unit_solve (hp : Γ ⊢[PRAAx] prime p)
    (eq : Γ ⊢[PRAAx] matEq (matMul B X m m k) A m k)
    (hb : Γ ⊢[PRAAx] integralRect p B m m)
    (nz : Γ ⊢[PRAAx] nonzero (determinant B m))
    (unit : Γ ⊢[PRAAx] ZT.eq (value p (determinant B m)) (ZT.ofNat zero))
    (ha : Γ ⊢[PRAAx] integralRect p (scaleMat q A m k) m k) :
    Γ ⊢[PRAAx] integralRect p (scaleMat q X m k) m k := by
  have inv := (unimodular_of_det_val_zero p B m hp hb nz unit).andE₂
  have hi := integralRect_scaleMat _ _ _ _ _ hp
    (RationalMatrixAlgebra.integral_one p hp) inv.andE₁
  exact scaled_solve hp eq inv.andE₂.andE₂ hi ha
    (rationalEq_symm (rationalEq_trans (rationalEq_of_eq
      (RationalDivision.multiply_one_left q)) (rationalEq_recode q)))

#print axioms solve_prefix
#print axioms scaled_solve
#print axioms smith_solve
#print axioms unit_solve

end LeanProofs.IPRA.Analysis.RationalLocalInversion
