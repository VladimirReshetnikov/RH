import IPRADerivations.Analysis.Polynomials.CompanionMatrices.GaussianMonicTraceRestart
import IPRADerivations.Analysis.Polynomials.CompanionMatrices.RationalMonicCommutation

/-! # Moving an orbit shift to a matrix column

The constant-input column for X^(s+i)G is column i for X^s G.
The same is true after multiplication on the left by any matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 27700

namespace LeanProofs.IPRA.Analysis.GaussianMonicTrace

open_ipra


open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialMonicCompanion (rowShape subst_rowShape values_congr)
open GaussianPolynomialMultiplicationMatrix (slot slot_range stageF)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianMonicCompanionAction (multiplication_matrix_cell)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalRightMapRank (right_map_cell)
open GaussianRationalMatrixFiniteSums (scalarDot subst_scalarData scalar_body_at)
open RationalMonicAction (action subst_action)
open RationalSquareComposition (mul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def atPower (F G m s : PTm n) := action F (orbitRows F G m s) m
ipra_subst atPower

theorem power_cell (F G m s r i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hr : Γ ⊢[PRAAx] lt r m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (atPower F G m s) r i ≐ value F G m (s+i) (slot m r) :=
  (multiplication_matrix_cell _ _ _ _ _ _ r i hr hi).eqTrans
    (restart F G m s i _ hm hF hG (slot_range m r hr))

theorem power_column (F G m s r i : PTm n) (hm : Γ ⊢[PRAAx] le one m)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hr : Γ ⊢[PRAAx] lt r m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (atPower F G m (s+i)) r zero ≐ cell (atPower F G m s) r i := by
  refine (power_cell F G m _ r _ hm hF hG hr hm).eqTrans ?_
  refine .eqTrans ?_ (power_cell F G m s r i hm hF hG hr hi).eqSymm
  exact entry_congr (values_congr (congrAp2 stageF (add_zero _) (.eqRefl _)) (.eqRefl _) (.eqRefl _))
    (.eqRefl _)

theorem product_column (A F G m s r i : PTm n)
    (hF : Γ ⊢[PRAAx] rowShape F m zero) (hG : Γ ⊢[PRAAx] rowShape G m zero)
    (hr : Γ ⊢[PRAAx] lt r m) (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] cell (mul A (atPower F G m (s+i)) m) r zero ≐
      cell (mul A (atPower F G m s) m) r i := by
  have hm := le_trans (Common.one_le_succ i) hi
  refine (right_map_cell _ _ _ _ _ _ _ hr hm).eqTrans ?_
  refine .eqTrans ?_ (right_map_cell _ _ _ _ _ _ _ hr hi).eqSymm
  ipra_qsum_congr [hj] with [hm,hF,hG,hi] using [scalarDot,subst_scalarData,subst_atPower,subst_rowShape]
  ipra_scope j sh Δ
  exact (scalar_body_at _ _ _ _ j).eqTrans
    ((qmul_congr (.eqRefl _) (power_column (sh F) (sh G) (sh m) (sh s) j (sh i) hm hF hG hj hi)).eqTrans
      (scalar_body_at _ _ _ _ j).eqSymm)

#print axioms power_cell
#print axioms power_column
#print axioms product_column

end LeanProofs.IPRA.Analysis.GaussianMonicTrace
