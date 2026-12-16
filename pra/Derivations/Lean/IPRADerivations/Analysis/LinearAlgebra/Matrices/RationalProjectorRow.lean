import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalSymmetricFactorization
import IPRADerivations.Analysis.RationalArithmetic.FiniteSums.RationalIdentities.RationalDotBound

/-! # A row of a symmetric idempotent has squared mass equal to its diagonal entry -/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace LeanProofs.IPRA.Analysis.RationalProjectedEnergy

open_ipra
open RationalMatrixAlgebra
open RationalSignedPairing (squares)
open RationalFiniteSum (termwiseEq sum_ext subst_term)
open RationalArgmin (subst_rationalEq)
open RationalArithmetic (subst_multiply)
open RationalDivision (rationalEq_of_eq)
open RationalSymmetricFactorization (symmetric subst_symmetric)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open GaussianPolynomialDeterminantTerms (cell subst_cell)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalRowSpanGaussianEmbedding (column_body_at)
open GaussianRationalRowSpan (subst_columnData)
open RationalSymmetricFactorization (symmetric_at)
open RationalArgmin (rationalEq)
open RationalDivision (rationalEq_symm rationalEq_trans multiply_rationalEq_congr)

def isRow (c : PTm 2) (M N i w : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift N) ⟶
    rationalEq (inst2 c (var 0) (Syn.shift w)) (cell (Syn.shift M) (Syn.shift i) (var 0)))

ipra_subst isRow [Syn.shift_subst,Syn.subst_shift]

theorem row_at {c : PTm 2} {M N i w j : PTm n}
    (h : Γ ⊢[PRAAx] isRow c M N i w) (hj : Γ ⊢[PRAAx] lt j N) :
    Γ ⊢[PRAAx] rationalEq (inst2 c j w) (cell M i j) := by
  ipra_elim h at j with [hj] using [isRow,subst_rationalEq,subst_inst2,subst_cell]

theorem row_squares {c : PTm 2} {M N i w : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (sym : Γ ⊢[PRAAx] symmetric M N)
    (row : Γ ⊢[PRAAx] isRow c M N i w) :
    Γ ⊢[PRAAx] squares c N w ≐ cell (matMul M M N N N) i i := by
  refine Prf.eqTrans ?_ (matMul_cell M M N N N i i hi hi).eqSymm
  apply sum_ext
  unfold termwiseEq
  ipra_enter [hj] with [hi,sym,row] using [subst_rationalEq,subst_term,subst_columnData,subst_entry,
    subst_symmetric,subst_isRow]
  have e := row_at row hj
  have f := rationalEq_trans e (symmetric_at sym hi hj)
  apply rationalEq_of_eq
  refine Prf.eqTrans ?_ (column_body_at _ _ _ _).eqSymm
  unfold RationalFiniteSum.term inst2
  rw [subst_multiply]
  exact multiply_rationalEq_congr e f

theorem projector_row {c : PTm 2} {M N i w : PTm n}
    (hi : Γ ⊢[PRAAx] lt i N) (sym : Γ ⊢[PRAAx] symmetric M N)
    (idem : Γ ⊢[PRAAx] matEq (matMul M M N N N) M N N)
    (row : Γ ⊢[PRAAx] isRow c M N i w) :
    Γ ⊢[PRAAx] rationalEq (squares c N w) (inst2 c i w) :=
  rationalEq_trans (rationalEq_of_eq (row_squares hi sym row))
    (rationalEq_trans (matEq_at idem hi hi) (rationalEq_symm (row_at row hi)))

#print axioms projector_row

end LeanProofs.IPRA.Analysis.RationalProjectedEnergy
