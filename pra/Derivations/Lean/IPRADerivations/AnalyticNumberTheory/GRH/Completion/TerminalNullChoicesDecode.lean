import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesLive
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesPower
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleDigitOrder

/-! Decode the linear index of a term in the expansion. If there is
a step to read, even the radix for the choices must be positive. -/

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

variable (f : PTm 3)

def routeWord (M R i k t : PTm n) := append R i (quo t (pw M i)) k
def picksWord (M i t : PTm n) := rem t (pw M i)
ipra_subst routeWord
ipra_subst picksWord

theorem decode_term (M x N R i k t : PTm n) :
    Γ ⊢[PRAAx] inst2 (rectangleBody (pathChoiceMatrix f)) t
      (pairT (pw M i) (pairRouteData M x N R i k)) ≐
        pathChoice f M x N R (routeWord M R i k t) i (picksWord M i t) :=
  (rectangle_body_at _ _ _ _).eqTrans (path_choice_at _ _ _ _ _ _ _ _ _)

theorem decode_words (M R i k t : PTm n) (ht : Γ ⊢[PRAAx] lt t (pw R i * pw M i))
    (hk : Γ ⊢[PRAAx] lt k R) :
    Γ ⊢[PRAAx] digit R (routeWord M R i k t) i ≐ k ⋏ lt (picksWord M i t) (pw M i) := by
  have pos := OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) ht)
  have hw := Division.quo_lt_of_lt_mul (Common.pos_of_one_le pos)
    (lt_congr (.eqRefl _) (mul_comm _ _) ht)
  exact .andI (digit_new _ _ _ _ (le_trans (Common.one_le_succ _) hk) hw hk) (rem_lt _ _ pos)

theorem pick_digit_bound (M i u j : PTm n) (hu : Γ ⊢[PRAAx] lt u (pw M i))
    (hj : Γ ⊢[PRAAx] lt j i) : Γ ⊢[PRAAx] lt (digit M u j) M := by
  have e := Common.pos_of_one_le (le_trans (Common.one_le_succ _) hj)
  ipra_rw [e,pw_succ] at hu
  exact tuple_digit_bound _ _ _ (OrderTactics.one_le_of_mul_right (le_trans (Common.one_le_succ _) hu))

#print axioms decode_term
#print axioms decode_words
#print axioms pick_digit_bound

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
