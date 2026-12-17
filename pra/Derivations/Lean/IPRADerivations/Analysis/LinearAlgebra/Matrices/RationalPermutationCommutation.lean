import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalPermutationIsometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCyclicCommutation

/-! # Simultaneous reindexing and commutation with a permutation matrix

Right multiplication reads the column at the inverse index. Thus a
square matrix commutes with the permutation precisely when applying
the forward index map to both coordinates preserves every entry. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalPermutationMatrix

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalRowIndependence (transpose transpose_lookup)
open GaussianRationalPermutationSum (range_at inverse_at)
open RationalPermutationSum (permutes subst_permutes)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm)
open RationalMatrixAlgebra (matEq matEqRow matEq_at matEq_trans cell_congr
  matMul matMul_congr_left subst_matMul)
open RationalLocalOptimalCarry (transpose_matMul)
open RationalCyclicAction (commutes subst_commutes)

variable {n : ℕ} {Γ : List (Fm PTm n)}
variable {p q : PTm 2} {M N E z i j : PTm n}

theorem mul_right_at (E : PTm n) (perm : Γ ⊢[PRAAx] permutes p q N z)
    (hi : Γ ⊢[PRAAx] lt i M) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul E (matrix p N z) M N N) i j) (cell E i (inst2 q j z)) := by
  have hq := range_at q _ _ _ perm.andE₂.andE₁ hj
  have prod := matEq_trans (transpose_matMul E (matrix p N z) M N N)
    (matMul_congr_left (transpose E M N) N N M (transpose_inverse perm))
  refine rationalEq_trans (rationalEq_of_eq (transpose_lookup _ _ _ _ _ hj hi).eqSymm) ?_
  refine rationalEq_trans (matEq_at prod hj hi) ?_
  exact rationalEq_trans (mul_at _ perm.andE₂.andE₁ hj hi)
    (rationalEq_of_eq (transpose_lookup _ _ _ _ _ hq hi))

def invariantRow (p : PTm 2) (E N z i : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (cell (Syn.shift E) (inst2 p (Syn.shift i) (Syn.shift z)) (inst2 p (var 0) (Syn.shift z)))
      (cell (Syn.shift E) (Syn.shift i) (var 0)))

def invariant (p : PTm 2) (E N z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    invariantRow p (Syn.shift E) (Syn.shift N) (Syn.shift z) (var 0))

ipra_subst invariantRow [Syn.shift_subst,Syn.subst_shift,subst_rationalEq,subst_cell,subst_inst2]
ipra_subst invariant [Syn.shift_subst,Syn.subst_shift,subst_invariantRow]

theorem invariant_at (h : Γ ⊢[PRAAx] invariant p E N z)
    (hi : Γ ⊢[PRAAx] lt i N) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (cell E (inst2 p i z) (inst2 p j z)) (cell E i j) := by
  have row : Γ ⊢[PRAAx] invariantRow p E N z i := by
    ipra_elim h at i with [hi] using [invariant,subst_invariantRow]
  ipra_elim row at j with [hj] using [invariantRow,subst_rationalEq,subst_cell,subst_inst2]

theorem commutes_of_invariant (perm : Γ ⊢[PRAAx] permutes p q N z)
    (h : Γ ⊢[PRAAx] invariant p E N z) :
    Γ ⊢[PRAAx] commutes E (matrix p N z) N := by
  unfold commutes matEq matEqRow
  ipra_enter [hi,hj] with [perm,h] using [subst_permutes,subst_invariant,subst_cell,
    subst_rationalEq,subst_matrix,subst_matMul]
  have e := invariant_at h hi (range_at q _ _ _ perm.andE₂.andE₁ hj)
  have back := inverse_at q p _ _ _ perm.andE₂.andE₂.andE₂ hj
  refine rationalEq_trans (mul_right_at _ perm hi hj) (rationalEq_symm ?_)
  exact rationalEq_trans (mul_at _ perm.andE₁ hi hj) (rationalEq_trans
    (rationalEq_of_eq (cell_congr (.eqRefl _) (.eqRefl _) back.eqSymm)) e)

theorem invariant_of_commutes (perm : Γ ⊢[PRAAx] permutes p q N z)
    (h : Γ ⊢[PRAAx] commutes E (matrix p N z) N) :
    Γ ⊢[PRAAx] invariant p E N z := by
  unfold invariant invariantRow
  ipra_enter [hi,hj] with [perm,h] using [subst_permutes,subst_commutes,subst_matrix,
    subst_rationalEq,subst_cell,subst_inst2]
  have hp := range_at p _ _ _ perm.andE₁ hj
  have back := inverse_at p q _ _ _ perm.andE₂.andE₂.andE₁ hj
  refine rationalEq_trans (rationalEq_symm (mul_at _ perm.andE₁ hi hp)) ?_
  exact rationalEq_trans (rationalEq_symm (matEq_at h hi hp))
    (rationalEq_trans (mul_right_at _ perm hi hp)
      (rationalEq_of_eq (cell_congr (.eqRefl _) (.eqRefl _) back)))

#print axioms mul_right_at
#print axioms commutes_of_invariant
#print axioms invariant_of_commutes

end LeanProofs.IPRA.Analysis.RationalPermutationMatrix
