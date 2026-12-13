import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTransposeRows

/-! Transpose a Schur matrix through the actual rational pairing. Both
matrix dimensions and the lift parameter are arithmetic data. -/

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open RationalArithmetic (multiply subst_multiply)
open RationalAlgebra (multiply_congr)
open RationalIntegerNormalization (normalize)
open RationalFiniteFubini (subst_row subst_column)
open TerminalJetChain (column_pair pairing pushes pullback_at adjoint_scale covariant)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def columnAction (L : PTm 2) (K : PTm 3) (W : PTm 1) : PTm 2 :=
  RationalFiniteFubini.column (TerminalJetChain.first L K) (var 0) (inst1 W (var 1)) (var 1)

theorem column_action_at (L : PTm 2) (K : PTm 3) (W : PTm 1) (j x : PTm n) :
    inst2 (columnAction L K W) j x =
      RationalFiniteFubini.column (TerminalJetChain.first L K) j (inst1 W x) x := by
  simp only [columnAction,inst2,subst_column,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one]

theorem column_action_pushes (L : PTm 2) (K : PTm 3) (W : PTm 1) (J x : PTm n) :
    Γ ⊢[PRAAx] pushes L K (columnAction L K W) (inst1 W x) J x := by
  unfold pushes
  ipra_enter [_hj] using [subst_inst1]
  rw [column_action_at]
  exact .eqRefl _

theorem pair_at_point (L : PTm 2) (y : PTm 1) (W P x : PTm n) :
    Γ ⊢[PRAAx] pairRow L W P (inst1 y x) ≐
      pairRow (atPoint L y) W P x := by
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hi] using [subst_inst1,subst_pairT]
  refine (pair_body_at _ _ _ _).eqTrans (Prf.eqTrans ?_ (pair_body_at _ _ _ _).eqSymm)
  rw [at_point_value]
  exact .eqRefl _

theorem transpose_pair (L R : PTm 2) (K : PTm 3) (W y : PTm 1) (P J x : PTm n)
    (h : Γ ⊢[PRAAx] rowAction R K (inst1 W x) P J x) :
    Γ ⊢[PRAAx] pairRow L (inst1 W x) P (inst1 y x) ≐
      TerminalJetChain.pairing (columnAction (atPoint L y) K W) R J x :=
  (pair_at_point L y _ _ _).eqTrans ((read_row_action _ _ _ _ _ _ _ h).eqTrans
    ((RationalFiniteFubini.fubini _ _ _ _).eqTrans
      (column_pair _ _ _ _ _ _ _ (column_action_pushes _ _ _ _ _)).eqSymm))

#print axioms column_action_at
#print axioms column_action_pushes
#print axioms pair_at_point
#print axioms transpose_pair

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
