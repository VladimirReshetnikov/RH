import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalQuaternionGram

/-! # Rational Gram factors of four equal natural diagonal entries -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 23000

namespace LeanProofs.IPRA.Analysis.RationalQuaternion

open_ipra
open LeanProofs.IPRA.DiophantineNumberTheory.FourSquares (Wf D0 D1 D2 D3 bd four_squares)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalRowIndependence (transpose subst_transpose)
open GaussianRationalSyntheticBounds (natCode subst_natCode)
open RationalArithmetic (multiply)
open RationalAlgebra (multiply_congr)
open RationalBlockMatrices (subMat subMat_at)
open RationalBlockPartitions (blocks subst_blocks)
open RationalLocalInversion (scaleMat scaleMat_at subst_scaleMat)
open RationalLocalJacobi (matEq_blocks matEq_blocks_subMat)
open RationalMatrixAlgebra
open RationalTwoByTwo (gram of_entries at00 at01 at10 at11 low high)

variable {n : ℕ} {Γ : List (Fm PTm n)} {r c i j : PTm n}

private def uniform (t : PTm n) :=
  scaleMat (natCode t) (identityMat (two+two)) (two+two) (two+two)

private theorem diag (t : PTm n) (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two)
    (hr : Γ ⊢[PRAAx] lt (r+i) (two+two)) (hc : Γ ⊢[PRAAx] lt (c+j) (two+two))
    (eq : Γ ⊢[PRAAx] r+i ≐ c+j) :
    Γ ⊢[PRAAx] natCode t ≐ cell (subMat (uniform t) r c two two) i j := by
  refine Prf.eqSymm ((subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ((scaleMat_at _ _ _ _ _ _ hr hc).eqTrans
    ((multiply_congr (.eqRefl _) (identityMat_diag _ _ _ hr hc eq)).eqTrans ?_)))
  ipra_natcode

private theorem off (t : PTm n) (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two)
    (hr : Γ ⊢[PRAAx] lt (r+i) (two+two)) (hc : Γ ⊢[PRAAx] lt (c+j) (two+two))
    (ne : Γ ⊢[PRAAx] neg (r+i ≐ c+j)) :
    Γ ⊢[PRAAx] natCode zero ≐ cell (subMat (uniform t) r c two two) i j := by
  refine Prf.eqSymm ((subMat_at _ _ _ _ _ _ _ hi hj).eqTrans ((scaleMat_at _ _ _ _ _ _ hr hc).eqTrans
    ((multiply_congr (.eqRefl _) (identityMat_off _ _ _ hr hc ne)).eqTrans ?_)))
  ipra_natcode

private theorem diagonal_pair (t r : PTm n) (hr : Γ ⊢[PRAAx] le r two) :
    Γ ⊢[PRAAx] matEq (scalarPair t) (subMat (uniform t) r r two two) two two := by
  have h0 : Γ ⊢[PRAAx] lt (r+zero) (two+two) := by ipra_le! with [hr]
  have h1 : Γ ⊢[PRAAx] lt (r+one) (two+two) := by ipra_le! with [hr]
  have ne := Common.ne_of_lt (show Γ ⊢[PRAAx] lt (r+zero) (r+one) by ipra_le!)
  unfold scalarPair
  exact of_entries ((at00 _ _ _ _).eqTrans (diag t low low h0 h0 (.eqRefl _)))
    ((at01 _ _ _ _).eqTrans (off t low high h0 h1 ne))
    ((at10 _ _ _ _).eqTrans (off t high low h1 h0 (Order.ne_symm ne)))
    ((at11 _ _ _ _).eqTrans (diag t high high h1 h1 (.eqRefl _)))

private theorem off_pair (t r c : PTm n) (hr : Γ ⊢[PRAAx] le r two) (hc : Γ ⊢[PRAAx] le c two)
    (sep : Γ ⊢[PRAAx] lt (r+one) c ⋎ lt (c+one) r) :
    Γ ⊢[PRAAx] matEq (scalarPair zero) (subMat (uniform t) r c two two) two two := by
  have h {i j : PTm n} (hi : Γ ⊢[PRAAx] lt i two) (hj : Γ ⊢[PRAAx] lt j two) :
      Γ ⊢[PRAAx] natCode zero ≐ cell (subMat (uniform t) r c two two) i j := by
    refine off t hi hj (by ipra_le! with [hr,hi]) (by ipra_le! with [hc,hj]) ?_
    ipra_cases sep as [a,b] with [hi,hj]
    · exact Common.ne_of_lt (by ipra_le! with [hi,a])
    exact Order.ne_symm (Common.ne_of_lt (by ipra_le! with [hj,b]))
  unfold scalarPair
  exact of_entries ((at00 _ _ _ _).eqTrans (h low low)) ((at01 _ _ _ _).eqTrans (h low high))
    ((at10 _ _ _ _).eqTrans (h high low)) ((at11 _ _ _ _).eqTrans (h high high))

private theorem scalar_blocks (t : PTm n) :
    Γ ⊢[PRAAx] matEq (blocks (scalarPair t) (scalarPair zero) (scalarPair zero) (scalarPair t)
      two two two two) (uniform t) (two+two) (two+two) := by
  refine matEq_trans ?_ (matEq_symm (matEq_blocks_subMat _ _ _ _ _))
  exact matEq_blocks (diagonal_pair _ _ (zero_le _))
    (off_pair _ _ _ (zero_le _) (le_refl _) (.orI₁ (by ipra_le!)))
    (off_pair _ _ _ (le_refl _) (zero_le _) (.orI₂ (by ipra_le!)))
    (diagonal_pair _ _ (le_refl _))

def factor (t : PTm n) := quaternion (Wf t 0) (Wf t 1) (Wf t 2) (Wf t 3)

ipra_subst factor [subst_quaternion,Wf,D0,D1,D2,D3,bd,Foundations.BoundedReflection.wit,
  Search.mu,rem,quo,subst_ap2]

theorem factor_gram (t : PTm n) :
    Γ ⊢[PRAAx] matEq (matMul (transpose (factor t) (num 4) (num 4)) (factor t) (num 4) (num 4) (num 4))
      (scaleMat (natCode t) (identityMat (num 4)) (num 4) (num 4)) (num 4) (num 4) := by
  have w : Γ ⊢[PRAAx] num 4 ≐ two+two := by ipra_ring
  ipra_rw [w] using [subst_matEq,subst_matMul,subst_transpose,subst_scaleMat,subst_identityMat]
  refine matEq_trans (quaternion_blocks _ _ _ _) (matEq_trans ?_ (scalar_blocks t))
  ipra_rw [four_squares t] using [subst_matEq,subst_blocks,subst_scalarPair]
  exact matEq_refl _ _ _

#print axioms factor_gram

end LeanProofs.IPRA.Analysis.RationalQuaternion
