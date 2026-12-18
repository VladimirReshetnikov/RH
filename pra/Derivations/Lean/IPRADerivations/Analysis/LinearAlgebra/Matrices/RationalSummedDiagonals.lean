import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalDiagonalCharacter
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSchurRead
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalActionCancellation

/-! # Diagonal coefficients of a sum of translates

Given a representation whose translates of E have constant diagonals,
summing the diagonal coefficients tests the whole action sum on E.
Conversely a vanishing matrix product gives the sum of coefficients
by taking any diagonal entry. -/

set_option autoImplicit false
set_option maxHeartbeats 940000
set_option maxRecDepth 16000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open RationalArgmin (rationalEq rationalEq_congr subst_rationalEq)
open RationalBlockTriangular (zeroMat zeroMat_at)
open RationalCyclicAction (translatedDiagonals subst_translatedDiagonals)
open RationalDivision (rationalEq_of_eq rationalEq_trans rationalEq_symm multiply_rationalEq_congr
  rationalEq_refl multiply_zero_right)
open RationalFiniteSum (sum subst_sum term termwiseEq sum_ext)
open RationalGaussianEmbedding (scalarZero subst_scalarZero)
open RationalGreedySubspaceSelection (matSum matSum_at subst_matSum)
open private matSumCellBody_at from
  IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalGreedySubspaceSelection
open RationalIndependentColumns (idempotent)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (constantDiagonal subst_constantDiagonal trace_constant
  matTrace_mul_cyclic)
open RationalMetricTraceInequalities (sum_right right_at)
open RationalSignedPairing (moved moved_at)

variable {n : ℕ} {Γ : List (Fm PTm n)} {U c p q t : PTm 2}
  {E k N x w i j A M z : PTm n}

theorem translated_at (h : Γ ⊢[PRAAx] translatedDiagonals U c E k N x w)
    (hj : Γ ⊢[PRAAx] lt j N) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] rationalEq (cell (matMul (inst2 U j x) E k k k) i i) (inst2 c j w) := by
  ipra_specialize h at j as diag with [hj] using [translatedDiagonals,subst_constantDiagonal,
    subst_matMul,subst_inst2]
  ipra_elim diag at i with [hi] using [constantDiagonal,subst_rationalEq,subst_cell]

theorem diagonal_of_sum (h : Γ ⊢[PRAAx] translatedDiagonals U c E k N x w) :
    Γ ⊢[PRAAx] constantDiagonal (matMul (matSum U N x k) E k k k) k (sum c N w) := by
  unfold constantDiagonal
  ipra_enter [hi] with [h] using [subst_rationalEq,subst_cell,subst_matMul,subst_matSum,subst_sum,
    subst_translatedDiagonals]
  refine rationalEq_trans (matEq_at (sum_right U _ _ _ _) hi hi) ?_
  refine rationalEq_of_eq ((matSum_at _ _ _ _ _ _ hi hi).eqTrans ?_)
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hj] with [h,hi] using [subst_translatedDiagonals,subst_pairT]
  refine rationalEq_congr (matSumCellBody_at _ _ _ _ _).eqSymm (.eqRefl _) ?_
  rw [term]
  ipra_rw [right_at] using [subst_rationalEq,subst_cell]
  exact translated_at h hj hi

theorem diagonal_sum_zero (hk : Γ ⊢[PRAAx] le one k)
    (h : Γ ⊢[PRAAx] translatedDiagonals U c E k N x w)
    (vanish : Γ ⊢[PRAAx] matEq (matMul (matSum U N x k) E k k k) (zeroMat k k) k k) :
    Γ ⊢[PRAAx] rationalEq (sum c N w) scalarZero := by
  have hi : Γ ⊢[PRAAx] lt zero k := hk
  have d := diagonal_of_sum h
  ipra_specialize d at zero as e with [hi] using [constantDiagonal,subst_rationalEq,subst_cell]
  exact rationalEq_trans (rationalEq_symm e) (rationalEq_trans (matEq_at vanish hi hi)
    (rationalEq_of_eq (zeroMat_at _ _ _ _ hi hi)))

theorem cancels_of_diagonal (hn : Γ ⊢[PRAAx] le one N)
    (act : Γ ⊢[PRAAx] leftAction U p q N k x z)
    (op : Γ ⊢[PRAAx] preserves U E N k x)
    (idem : Γ ⊢[PRAAx] idempotent E k)
    (h : Γ ⊢[PRAAx] translatedDiagonals U c E k N x w)
    (vanish : Γ ⊢[PRAAx] rationalEq (sum c N w) scalarZero) :
    Γ ⊢[PRAAx] matEq (matMul (matSum U N x k) E k k k) (zeroMat k k) k k := by
  refine matEq_trans (matEq_symm (commute_matSum op)) (zero_sum_on_image hn act op idem ?_)
  exact (matTrace_mul_cyclic E _ k k).eqTrans ((trace_constant (diagonal_of_sum h)).eqTrans
    ((multiply_rationalEq_congr (rationalEq_refl _) vanish).eqTrans (multiply_zero_right _)))

def inInterval (t : PTm 2) (M N z : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift M) ⟶ lt (inst2 t (var 0) (Syn.shift z)) (Syn.shift N))
ipra_subst inInterval [Syn.shift_subst,Syn.subst_shift,subst_inst2]

theorem interval_at (s : Γ ⊢[PRAAx] inInterval t M N z) (hj : Γ ⊢[PRAAx] lt j M) :
    Γ ⊢[PRAAx] lt (inst2 t j z) N := by
  ipra_elim s at j with [hj] using [inInterval,subst_inst2]

theorem sampled_diagonals (h : Γ ⊢[PRAAx] translatedDiagonals U c E k N x w)
    (s : Γ ⊢[PRAAx] inInterval t M N z) :
    Γ ⊢[PRAAx] translatedDiagonals (moved t U) (moved t c) E k M (pairT z x) (pairT z w) := by
  unfold translatedDiagonals constantDiagonal
  ipra_enter [hj,hi] with [h,s] using [subst_translatedDiagonals,subst_inInterval,subst_rationalEq,
    subst_cell,subst_matMul,subst_inst2,subst_pairT]
  ipra_rw [moved_at t U,moved_at t c] using [subst_rationalEq,subst_cell,subst_matMul]
  exact translated_at h (interval_at s hj) hi

#print axioms translated_at
#print axioms diagonal_of_sum
#print axioms diagonal_sum_zero
#print axioms cancels_of_diagonal
#print axioms interval_at
#print axioms sampled_diagonals

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
