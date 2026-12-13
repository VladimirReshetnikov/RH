import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullFlattenCutoff

/-! Filter one summand by the degree conditions of a convolution
step. The two degrees are read from a single numerical path. -/

set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7300

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (append subst_append digit_new digit_before)
open RationalGaussianEmbedding (scalarZero scalarOne subst_scalarZero subst_scalarOne)
open RationalArithmetic (select subst_select select_zero select_one multiply subst_multiply)
open RationalAlgebra (multiply_congr multiply_commutative multiply_associative)
open TerminalJetExponential (multiply_zero_left multiply_zero_right)
open RationalFiniteSum (subst_sum sum_well_formed)
open TerminalJetChain (sum_of_zero)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at subst_choiceData tupleData subst_tupleData)
open RationalScalarDeterminantGaussianEmbedding (product_zero product_succ)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def jumpAllowed (N i d e : PTm n) :=
  le d e ⋏ (lt (monus e d) (succ N) ⋏ le e (succ i*N))
ipra_subst jumpAllowed

def keepJump (N i d e z : PTm n) :=
  select (eqb (monus d e) zero) scalarZero
    (keepPath (monus e d) (succ N) (select (eqb (monus e (succ i*N)) zero) scalarZero z))
ipra_subst keepJump

theorem jump_test (N i d e : PTm n) :
    Γ ⊢[PRAAx] jumpAllowed N i d e ⋎ neg (jumpAllowed N i d e) := by
  unfold jumpAllowed
  ipra_bdec

theorem keep_jump (N i d e z : PTm n) (h : Γ ⊢[PRAAx] jumpAllowed N i d e) :
    Γ ⊢[PRAAx] keepJump N i d e z ≐ z :=
  (select_one _ _ _ (eqb_of_eq h.andE₁)).eqTrans
    ((select_one _ _ _ (Totatives.sg_lt h.andE₂.andE₁)).eqTrans
      (select_one _ _ _ (eqb_of_eq h.andE₂.andE₂)))

theorem drop_jump (N i d e z : PTm n) (h : Γ ⊢[PRAAx] neg (jumpAllowed N i d e)) :
    Γ ⊢[PRAAx] keepJump N i d e z ≐ scalarZero := by
  ipra_cases (lt_or_le e d) as [back,forward] with [h]
  · exact select_zero _ _ _ (eqb_of_ne (.impI (le_lt_absurd _ Prf.hyp0 back.wk)))
  refine (select_one _ _ _ (eqb_of_eq forward)).eqTrans ?_
  ipra_cases (lt_or_le (monus e d) (succ N)) as [inside,outside] with [forward,h]
  · refine (select_one _ _ _ (Totatives.sg_lt inside)).eqTrans ?_
    exact select_zero _ _ _ (eqb_of_ne (.impI (h.wk.impE (.andI forward.wk (.andI inside.wk Prf.hyp0)))))
  exact select_zero _ _ _ (Totatives.sg_le outside)

#print axioms jump_test
#print axioms keep_jump
#print axioms drop_jump

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
