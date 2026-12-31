import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianJacobiBlock
import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixEnergy

/-! # Rotating two selected columns of a Gaussian matrix

The entries outside the selected pair keep their original codes.
The real part of the off-diagonal Gram entry uses a rational sum
over the same rows as the two column energies. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 17500

namespace LeanProofs.IPRA.Analysis.GaussianJacobi

open_ipra
open GaussianMatrixEnergy (column entry_at)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table)
open GaussianRationalMetric (qnormSq)
open RationalAlgebra (add_congr)
open RationalArithmetic (add negative)
open RationalGaussianEmbedding (scalarZero)
open RationalGaussianRealPart (rational_sum_zero)
open RationalMatrixAlgebra (isEq condVal condVal_one condVal_zero isEq_self isEq_of_ne)

variable {n : ℕ} {Γ : List (Fm PTm n)} {T m k i j r x c s : PTm n}

def turnAt (T i j c s r x : PTm n) :=
  let u := cell T r i
  let v := cell T r j
  condVal (isEq i x) (mix c s u v)
    (condVal (isEq j x) (mix (negative s) c u v) (cell T r x))

ipra_subst turnAt [subst_mix,subst_cell]

private def turnBody : PTm 3 :=
  let data := sndT (var 2)
  let ij := fstT data
  let cs := sndT data
  turnAt (fstT (var 2)) (fstT ij) (sndT ij) (fstT cs) (sndT cs) (var 0) (var 1)

def turn (T m k i j c s : PTm n) :=
  table turnBody m k (pairT T (pairT (pairT i j) (pairT c s)))

ipra_subst turn [subst_table]

theorem turn_at (T i j c s : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hx : Γ ⊢[PRAAx] lt x k) :
    Γ ⊢[PRAAx] cell (turn T m k i j c s) r x ≐ turnAt T i j c s r x := by
  ipra_table hr hx [turnBody,subst_turnAt]

theorem turn_first (T j c s : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hi : Γ ⊢[PRAAx] lt i k) :
    Γ ⊢[PRAAx] cell (turn T m k i j c s) r i ≐ mix c s (cell T r i) (cell T r j) :=
  (turn_at _ _ _ _ _ hr hi).eqTrans (condVal_one (isEq_self _))

theorem turn_second (T c s : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hj : Γ ⊢[PRAAx] lt j k)
    (hne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (turn T m k i j c s) r j ≐ mix (negative s) c (cell T r i) (cell T r j) :=
  ipra_chain [turn_at _ _ _ _ _ hr hj,condVal_zero (isEq_of_ne hne),condVal_one (isEq_self _)]

theorem turn_other (T c s : PTm n) (hr : Γ ⊢[PRAAx] lt r m) (hx : Γ ⊢[PRAAx] lt x k)
    (hix : Γ ⊢[PRAAx] neg (i ≐ x)) (hjx : Γ ⊢[PRAAx] neg (j ≐ x)) :
    Γ ⊢[PRAAx] cell (turn T m k i j c s) r x ≐ cell T r x :=
  ipra_chain [turn_at _ _ _ _ _ hr hx,condVal_zero (isEq_of_ne hix),condVal_zero (isEq_of_ne hjx)]

def crossBody : PTm 2 :=
  let u := fstT (var 1)
  let ij := sndT (var 1)
  realPair (cell u (var 0) (fstT ij)) (cell u (var 0) (sndT ij))

def cross (T m i j : PTm n) := RationalFiniteSum.sum crossBody m (pairT T (pairT i j))

ipra_subst cross [RationalFiniteSum.subst_sum]

theorem cross_at (T i j r : PTm n) :
    Γ ⊢[PRAAx] RationalFiniteSum.term crossBody r (pairT T (pairT i j)) ≐
      realPair (cell T r i) (cell T r j) := by
  simp only [RationalFiniteSum.term,crossBody,inst2,subst_realPair,subst_cell,subst_fstT,subst_sndT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one]
  ipra_pair_simp using [subst_realPair,subst_cell]

theorem column_zero (T i : PTm n) : Γ ⊢[PRAAx] column T zero i ≐ scalarZero :=
  rational_sum_zero _ _

theorem column_succ (T m i : PTm n) :
    Γ ⊢[PRAAx] column T (succ m) i ≐ add (column T m i) (qnormSq (cell T m i)) :=
  (RationalFiniteSum.sum_succ _ _ _).eqTrans (add_congr (.eqRefl _) (entry_at _ _ _))

theorem cross_zero (T i j : PTm n) : Γ ⊢[PRAAx] cross T zero i j ≐ scalarZero :=
  rational_sum_zero _ _

theorem cross_succ (T m i j : PTm n) :
    Γ ⊢[PRAAx] cross T (succ m) i j ≐ add (cross T m i j) (realPair (cell T m i) (cell T m j)) :=
  (RationalFiniteSum.sum_succ _ _ _).eqTrans (add_congr (.eqRefl _) (cross_at _ _ _ _))

#print axioms subst_turnAt
#print axioms subst_turn
#print axioms subst_cross
#print axioms turn_at
#print axioms turn_first
#print axioms turn_second
#print axioms turn_other
#print axioms cross_at
#print axioms column_zero
#print axioms column_succ
#print axioms cross_zero
#print axioms cross_succ

end LeanProofs.IPRA.Analysis.GaussianJacobi
