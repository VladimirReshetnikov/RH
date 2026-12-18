import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicCyclicAction
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicCommutation
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalCommutingColumns

/-! # The norm of one minus a monic residue

Read the coefficients of 1 − g from the first column of I − U. The
column determines the whole matrix since I − U commutes with each
monomial action in the power basis.
-/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 12000

namespace LeanProofs.IPRA.Analysis.RationalMonicCyclicAction

open_ipra
open GaussianPolynomialDeterminantTerms (subst_cell)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalColumnComposition (first join restrict)
open RationalCyclicAction (difference subst_difference commutes commute_difference equal_at_generator)
open RationalElementaryMatrices (swapMat)
open RationalGaussianEmbedding (embed_eq_iff)
open RationalMatrixAlgebra
open RationalMonicRepresentation (represented first_column read subst_read)
open RationalMonicScalarNorm (multiplicationMatrix subst_multiplicationMatrix norm)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open RationalScalarRows (rows shaped subst_rows)
open RationalSquareComposition (lift subst_lift trans symm compose mul subst_mul same subst_same)

variable {n : ℕ} {Γ : List (Fm PTm n)} {F G H m : PTm n}

private theorem exchange {A B : PTm n}
    (c : Γ ⊢[PRAAx] same (mul (lift A m) (lift B m) m) (mul (lift B m) (lift A m) m) m) :
    Γ ⊢[PRAAx] commutes A B m := by
  unfold commutes matEq matEqRow
  ipra_enter [hi,hj] with [c] using [subst_matMul,subst_rationalEq,subst_cell,subst_same,subst_mul,subst_lift]
  ipra_scope [i,j] sh Δ shifting [A,B,m]
  exact (embed_eq_iff _ _).iffMp ((matMul_cell_rightMap A' B' m' m' m' i j hi hj).eqTrans
    ((RationalSquareComposition.get c hi hj).eqTrans (matMul_cell_rightMap B' A' m' m' m' i j hi hj).eqSymm))

theorem lifted (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] same (lift (multiplicationMatrix F G m) m) (RationalMonicAction.action F G m) m :=
  represented F G m hm hf hg

private theorem transfer {A B X Y : PTm n}
    (a : Γ ⊢[PRAAx] same (lift A m) X m)
    (b : Γ ⊢[PRAAx] same (lift B m) Y m)
    (h : Γ ⊢[PRAAx] same (mul X Y m) (mul Y X m) m) :
    Γ ⊢[PRAAx] commutes A B m := by
  have ab := RationalSquareComposition.compose a b
  have ba := RationalSquareComposition.compose b a
  have t := RationalSquareComposition.trans h (RationalSquareComposition.symm ba)
  have u := RationalSquareComposition.trans ab t
  exact exchange (A := A) (B := B) (m := m) u

theorem commute (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero)
    (hh : Γ ⊢[PRAAx] rowShape H m zero) :
    Γ ⊢[PRAAx] commutes (multiplicationMatrix F G m) (multiplicationMatrix F H m) m := by
  exact transfer (A := multiplicationMatrix F G m) (B := multiplicationMatrix F H m)
    (X := RationalMonicAction.action F G m) (Y := RationalMonicAction.action F H m) (m := m)
    (lifted hm hf hg) (lifted hm hf hh) (RationalMonicCommutation.commute F G H m)

def coefficients (X m : PTm n) := rows (read X m) m
ipra_subst coefficients [subst_rows,subst_read]

theorem read_back (X : PTm n) (hm : Γ ⊢[PRAAx] le one m) (hf : Γ ⊢[PRAAx] rowShape F m zero) :
    Γ ⊢[PRAAx] first (lift (multiplicationMatrix F (coefficients X m) m) m) (lift X m) m :=
  join (restrict (lifted (G := coefficients X m) hm hf (shaped (read X m) m))) (first_column F X m)

def oneMinus (F G m : PTm n) := coefficients (difference (multiplicationMatrix F G m) m) m
ipra_subst oneMinus [subst_coefficients,subst_difference,subst_multiplicationMatrix]

theorem oneMinus_shape (F G m : PTm n) : Γ ⊢[PRAAx] rowShape (oneMinus F G m) m zero :=
  shaped (read (difference (multiplicationMatrix F G m) m) m) m

theorem difference_action (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] matEq (multiplicationMatrix F (oneMinus F G m) m)
      (difference (multiplicationMatrix F G m) m) m m := by
  unfold matEq matEqRow
  ipra_enter [hi,hj] with [hm,hf,hg] using [subst_rowShape,subst_rationalEq,subst_cell,
    subst_oneMinus,subst_difference,subst_multiplicationMatrix]
  ipra_scope [i,j] sh Δ shifting [F,G,m]
  have act := read_back (swapMat m' zero j) hm hf
  have shape : Δ ⊢[PRAAx] rowShape (coefficients (swapMat m' zero j) m') m' zero := shaped (read (swapMat m' zero j) m') m'
  exact equal_at_generator (i := i) (j := j) (m := m')
    (C := multiplicationMatrix F' (coefficients (swapMat m' zero j) m') m')
    (A := multiplicationMatrix F' (oneMinus F' G' m') m')
    (B := difference (multiplicationMatrix F' G' m') m')
    hi hj act (commute hm hf shape (oneMinus_shape F' G' m'))
    (commute_difference (commute hm hf shape hg))
    (read_back (difference (multiplicationMatrix F' G' m') m') hm hf)

theorem difference_norm (hm : Γ ⊢[PRAAx] le one m)
    (hf : Γ ⊢[PRAAx] rowShape F m zero) (hg : Γ ⊢[PRAAx] rowShape G m zero) :
    Γ ⊢[PRAAx] rationalEq (norm F (oneMinus F G m) m)
      (determinant (difference (multiplicationMatrix F G m) m) m) :=
  determinant_congr_matEq (multiplicationMatrix F (oneMinus F G m) m)
    (difference (multiplicationMatrix F G m) m) m (difference_action hm hf hg)

#print axioms commute
#print axioms difference_action
#print axioms difference_norm

end LeanProofs.IPRA.Analysis.RationalMonicCyclicAction
