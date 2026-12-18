import IPRADerivations.Analysis.LinearAlgebra.Matrices.GaussianMatrixTrace

/-! # Prescribing just the real diagonal of a Gaussian matrix

This modification does not constrain the signs of imaginary parts.
All off-diagonal entries retain their original codes. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 19000

namespace LeanProofs.IPRA.Analysis.GaussianMatrixEnergy

open_ipra
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalFiberVandermonde (table subst_table table_lookup)
open RationalArgmin (rationalEq subst_rationalEq)
open RationalDivision (rationalEq_of_eq)
open RationalGaussianProduct (project project_at subst_project)
open RationalMatrixAlgebra (condVal condVal_one condVal_zero subst_condVal)
open RationalMatrixTraceAndProjectors (constantDiagonal subst_constantDiagonal)

variable {n : ℕ} {Γ : List (Fm PTm n)} {A s i j x : PTm n}

private def realDiagonalBody : PTm 3 :=
  let c := cell (fstT (var 2)) (var 0) (var 1)
  condVal (eqb (var 0) (var 1)) (pairT (sndT (var 2)) (sndT c)) c

def withRealDiagonal (A s x : PTm n) := table realDiagonalBody s s (pairT A x)

ipra_subst withRealDiagonal [subst_table]

theorem withRealDiagonal_at (A x : PTm n) (hi : Γ ⊢[PRAAx] lt i s) (hj : Γ ⊢[PRAAx] lt j s) :
    Γ ⊢[PRAAx] cell (withRealDiagonal A s x) i j ≐
      condVal (eqb i j) (pairT x (sndT (cell A i j))) (cell A i j) := by
  refine (table_lookup realDiagonalBody s s (pairT A x) i j hi hj).eqTrans ?_
  simp only [realDiagonalBody,subst_condVal,subst_eqb,subst_pairT,subst_sndT,subst_cell,subst_fstT,
    Syn.subst_var,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,
    Matrix.head_cons,Matrix.tail_cons]
  ipra_pair_simp using [subst_condVal,subst_pairT,subst_sndT,subst_cell]

theorem withRealDiagonal_hit (A x : PTm n) (hi : Γ ⊢[PRAAx] lt i s) :
    Γ ⊢[PRAAx] cell (withRealDiagonal A s x) i i ≐ pairT x (sndT (cell A i i)) :=
  (withRealDiagonal_at A x hi hi).eqTrans (condVal_one (eqb_of_eq (.eqRefl i)))

theorem withRealDiagonal_miss (A x : PTm n) (hi : Γ ⊢[PRAAx] lt i s) (hj : Γ ⊢[PRAAx] lt j s)
    (ne : Γ ⊢[PRAAx] neg (i ≐ j)) :
    Γ ⊢[PRAAx] cell (withRealDiagonal A s x) i j ≐ cell A i j :=
  (withRealDiagonal_at A x hi hj).eqTrans (condVal_zero (eqb_of_ne ne))

theorem real_diagonal (A s x : PTm n) :
    Γ ⊢[PRAAx] constantDiagonal (project (withRealDiagonal A s x) s s) s x := by
  unfold constantDiagonal
  ipra_enter [hi] using [subst_rationalEq,subst_cell,subst_project,subst_withRealDiagonal]
  exact rationalEq_of_eq ((project_at _ hi hi).eqTrans
    ((congrFst (withRealDiagonal_hit _ _ hi)).eqTrans (fst_pair _ _)))

theorem real_diagonal_row {T : PTm 2} {t k : PTm n}
    (e : Γ ⊢[PRAAx] inst2 T k t ≐ withRealDiagonal A s x) :
    Γ ⊢[PRAAx] constantDiagonal (inst2 (realRows T) k (pairT s t)) s x := by
  ipra_rw [realRows_at T s t k,e] using [subst_constantDiagonal,subst_project]
  exact real_diagonal A s x

#print axioms withRealDiagonal_hit
#print axioms withRealDiagonal_miss
#print axioms real_diagonal_row

end LeanProofs.IPRA.Analysis.GaussianMatrixEnergy
