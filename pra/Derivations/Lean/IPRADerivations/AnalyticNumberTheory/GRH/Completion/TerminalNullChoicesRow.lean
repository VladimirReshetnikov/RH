import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesPair

/-! For each fixed path, sum all coefficient choices. -/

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
open GaussianRationalFubini (row_body_at row_entry)
open RationalFiniteFubini (rowFirst row_sum_at)
open GaussianRationalFiniteProduct (offset_at)
open RationalSumSegments (sum_congr)
open RationalGaussianRealPart (rational_sum_zero)
open LeanProofs.IPRA.Foundations.RuntimeWordAppend (divide_unique)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem path_choice_yes (f : PTm 3) (M x N R i k w : PTm n)
    (ok : Γ ⊢[PRAAx] digit R (append R i w k) zero ≐ zero) :
    Γ ⊢[PRAAx] RationalFiniteFubini.row (pathChoiceMatrix f) w (pw M i) (pairRouteData M x N R i k) ≐
      walkPick f M x N R (append R i w k) i := by
  refine TerminalJetChain.sum_eq _ _ _ _ _ ?_
  ipra_enter [_hu] with [ok] using [subst_pairT,subst_digit,subst_append,subst_pairRouteData,
    GaussianRationalTupleExpansion.subst_tupleData,subst_walkData]
  rw [← row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((path_choice_at _ _ _ _ _ _ _ _ _).eqTrans ?_)
  exact (select_one _ _ _ (eqb_of_eq ok)).eqTrans (pick_body_at _ _ _ _ _).eqSymm

theorem path_choice_no (f : PTm 3) (M x N R i k w : PTm n)
    (bad : Γ ⊢[PRAAx] neg (digit R (append R i w k) zero ≐ zero)) :
    Γ ⊢[PRAAx] RationalFiniteFubini.row (pathChoiceMatrix f) w (pw M i) (pairRouteData M x N R i k) ≐
      scalarZero := by
  refine sum_of_zero _ _ _ ?_
  ipra_enter [_hu] with [bad] using [subst_pairT,subst_digit,subst_append,subst_pairRouteData,
    subst_scalarZero]
  rw [← row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((path_choice_at _ _ _ _ _ _ _ _ _).eqTrans ?_)
  exact select_zero _ _ _ (eqb_of_ne bad)

theorem path_choice_row (f : PTm 3) (M x A N R i k w : PTm n)
    (h : Γ ⊢[PRAAx] rowCoefficients f M x A N)
    (hw : Γ ⊢[PRAAx] lt w (pw R i)) (hk : Γ ⊢[PRAAx] lt k R) :
    Γ ⊢[PRAAx] pathValue A N R w i k ≐
      RationalFiniteFubini.row (pathChoiceMatrix f) w (pw M i) (pairRouteData M x N R i k) := by
  refine (path_append_target _ _ _ _ _ _ (le_trans (Common.one_le_succ _) hk) hw hk).eqTrans ?_
  ipra_cases (eq_or_ne (digit R (append R i w k) zero) zero) as [ok,bad] with [h]
  · exact (valid_walk _ _ _ _ _ _ _ _ h ok).eqTrans (path_choice_yes _ _ _ _ _ _ _ _ ok).eqSymm
  · exact (invalid_walk _ _ _ _ _ _ _ _ h bad).eqTrans (path_choice_no _ _ _ _ _ _ _ _ bad).eqSymm

#print axioms path_choice_yes
#print axioms path_choice_no
#print axioms path_choice_row

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
