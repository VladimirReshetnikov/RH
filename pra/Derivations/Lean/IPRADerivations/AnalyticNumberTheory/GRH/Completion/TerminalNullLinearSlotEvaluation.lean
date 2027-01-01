import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotPolynomial
import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianFillingPowerSpecialization
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSubstEvaluation

/-! A row polynomial evaluated at z is the original finite linear form
at the vector of Kronecker powers of z. -/

set_option autoImplicit false
set_option maxHeartbeats 1350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.SequenceComposition (length subst_length)
open GaussianRationalHorner (qadd qzero evaluate subst_evaluate)
open GaussianRationalPolynomialBuffers (zeros added zeros_length added_length zeros_evaluation
  added_evaluation subst_zeros subst_added)
open GaussianRationalReciprocal (power subst_power)
open GaussianRationalSyntheticDivision (qadd_congr)
open GaussianRationalFiniteSum (subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_piece_at (M i b H a U z : PTm n)
    (bound : Γ ⊢[PRAAx] lt (fstT (cell M i a)) U) :
    Γ ⊢[PRAAx] evaluate (linearPiece M i b H a) z ≐
      inst2 linearTerm a (linearData M (powerVector b z U) i) := by
  refine (linear_monomial_value _ _ _ _).eqTrans (Prf.eqTrans ?_ (linear_term_at _ _ _ _).eqSymm)
  exact qmul_congr (.eqRefl _) (power_vector_at _ _ _ _ bound).eqSymm

theorem linear_step_value (M m i b H U z : PTm n)
    (bound : Γ ⊢[PRAAx] lt (fstT (cell M i m)) U)
    (room : Γ ⊢[PRAAx] le (pw b (fstT (cell M i m))) H)
    (ih : Γ ⊢[PRAAx] evaluate (linearPolynomial M m i b H) z ≐
      linearForm M (powerVector b z U) m i) :
    Γ ⊢[PRAAx] evaluate (linearPolynomial M (succ m) i b H) z ≐
      linearForm M (powerVector b z U) (succ m) i := by
  ipra_rw [linear_polynomial_step M m i b H] using [subst_evaluate]
  refine (added_evaluation _ _ _ _ (linear_polynomial_length _ _ _ _ _)
    (linear_monomial_length _ _ _ room)).eqTrans ?_
  exact (qadd_congr ih (linear_piece_at _ _ _ _ _ _ _ bound)).eqTrans
    (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm

theorem linear_buffer_value (M m i b U z : PTm n) (hb : Γ ⊢[PRAAx] le one b)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift m) ⟶
      lt (fstT (cell (Syn.shift M) (Syn.shift i) (var 0))) (Syn.shift U))) :
    Γ ⊢[PRAAx] evaluate (linearPolynomial M m i b (pw b U)) z ≐
      linearForm M (powerVector b z U) m i := by
  ipra_induct_upto m using [subst_evaluate,subst_linearPolynomial,subst_linearForm,subst_powerVector]
  · ipra_rw [linear_polynomial_zero M i b (pw b U)] using [subst_evaluate]
    exact (zeros_evaluation _ _).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm
  · ipra_step [ih,ha] with [hb] using [subst_evaluate,subst_linearPolynomial,subst_linearForm,
      subst_powerVector]
    have bound := h.allOpen.wk.wk.impE ha
    exact linear_step_value _ _ _ _ _ _ _ bound (pw_le_pw_exp hb (le_of_lt bound)) ih

#print axioms linear_piece_at
#print axioms linear_step_value
#print axioms linear_buffer_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
