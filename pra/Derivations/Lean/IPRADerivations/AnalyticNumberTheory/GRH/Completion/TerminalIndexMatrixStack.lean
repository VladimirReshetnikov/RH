import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalIndexPadding

/-! Compute the two changes by multiplying the raw polynomial
coordinate tables. The matrix on the left acts on the adjoint, so
its outer transpose must be taken before storing the new stack. -/

set_option autoImplicit false
set_option maxHeartbeats 280000
set_option maxRecDepth 6200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (table table_lookup)
open GaussianRationalMatrixFiniteSums (scalarDot)
open GaussianRationalRowIndependence (transpose transpose_lookup subst_transpose)
open TerminalCrossPolynomial (value dot evaluation subst_dot subst_value)
open TerminalCrossStack (stack adjoint subst_stack subst_adjoint)
open TerminalIndexSplit (tableAt subst_tableAt)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def product (A B d r s t : PTm n) :=
  table TerminalCrossGram.body r t (pairT (pairT (transpose A r s) B) (pairT d s))

def left (P A d h k : PTm n) :=
  transpose (product A (transpose P h k) d k k h) k h

def right (Q B d h k : PTm n) := product Q B d h k k

ipra_subst product
ipra_subst left [subst_product,subst_transpose]
ipra_subst right [subst_product]

theorem lookup (A B d r s t i j : PTm n) (hi : Γ ⊢[PRAAx] lt i r) (hj : Γ ⊢[PRAAx] lt j t) :
    Γ ⊢[PRAAx] cell (product A B d r s t) i j ≐ dot (transpose A r s) B d i j s := by
  refine (table_lookup TerminalCrossGram.body r t (pairT (pairT (transpose A r s) B) (pairT d s)) i j hi hj).eqTrans ?_
  ipra_eval [TerminalCrossGram.body]

theorem left_dot (P A d h k z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i k) (hj : Γ ⊢[PRAAx] lt j h) :
    Γ ⊢[PRAAx] value (cell (left P A d h k) j i) (d+d) z ≐
      scalarDot (tableAt A k d z) (adjoint (pad P d h k) (d+d) h k z) k i j := by
  have e := (transpose_lookup (product A (transpose P h k) d k k h) k h j i hj hi).eqTrans
    (lookup _ _ _ _ _ _ _ _ hi hj)
  refine (TerminalCrossPolynomial.congr e).eqTrans (evaluation _ _ _ _ _ _ _ _ _ ?_)
  ipra_enter [ht] with [hi,hj] using [subst_pad,subst_tableAt,subst_adjoint,subst_transpose,subst_value]
  exact .andI ((read_basis _ _ _ _ _ _ hi ht).eqTrans
      (TerminalCrossPolynomial.congr (transpose_lookup _ _ _ _ _ ht hi).eqSymm))
    ((read_left _ _ _ _ _ _ _ ht hj).eqTrans
      (TerminalCrossPolynomial.congr (transpose_lookup _ _ _ _ _ ht hj).eqSymm))

theorem right_dot (Q B d h k z i j : PTm n) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j k) :
    Γ ⊢[PRAAx] value (cell (right Q B d h k) i j) (d+d) z ≐
      scalarDot (stack false (pad Q d h k) (d+d) h k z) (tableAt B k d z) k i j := by
  have e := lookup Q B d h k k i j hi hj
  refine (TerminalCrossPolynomial.congr e).eqTrans (evaluation _ _ _ _ _ _ _ _ _ ?_)
  ipra_enter [ht] with [hi,hj] using [subst_pad,subst_tableAt,subst_stack,subst_transpose,subst_value]
  exact .andI ((read_right _ _ _ _ _ _ _ hi ht).eqTrans
      (TerminalCrossPolynomial.congr (transpose_lookup _ _ _ _ _ ht hi).eqSymm))
    (read_basis _ _ _ _ _ _ ht hj)

#print axioms lookup
#print axioms left_dot
#print axioms right_dot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalIndexStack
