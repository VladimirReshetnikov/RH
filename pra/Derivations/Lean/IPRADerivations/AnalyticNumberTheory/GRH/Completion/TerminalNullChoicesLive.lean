import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullChoicesPair

/-! A live term forces every selected factor to be nonzero, including
when a later multiplication would introduce a second zero. -/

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

theorem pick_product_zero (f : PTm 3) (M j r u x : PTm n)
    (h : Γ ⊢[PRAAx] inst3 f j (digit M u j) x ≐ scalarZero) :
    Γ ⊢[PRAAx] pickProduct f M (succ j + r) u x ≐ scalarZero := by
  ipra_induct_upto r using [subst_pickProduct,subst_scalarZero]
  · ipra_rw [add_zero] using [subst_pickProduct]
    exact (pick_product_next _ _ _ _ _).eqTrans
      ((multiply_congr (.eqRefl _) h).eqTrans (multiply_zero_right _))
  · ipra_step [ih,_hr] using [subst_pickProduct,subst_scalarZero]
    ipra_rw [add_succ] using [subst_pickProduct]
    exact (pick_product_next _ _ _ _ _).eqTrans
      ((multiply_congr ih (.eqRefl _)).eqTrans (multiply_zero_left _))

theorem pick_product_live (f : PTm 3) (M i j u x : PTm n)
    (h : Γ ⊢[PRAAx] neg (pickProduct f M i u x ≐ scalarZero)) (hj : Γ ⊢[PRAAx] lt j i) :
    Γ ⊢[PRAAx] neg (inst3 f j (digit M u j) x ≐ scalarZero) := by
  refine .impI (h.wk.impE ?_)
  ipra_rw [eq_add_of_le hj.wk] using [subst_pickProduct]
  exact pick_product_zero _ _ _ _ _ _ Prf.hyp0

theorem path_choice_live (f : PTm 3) (M x N R v i u : PTm n)
    (h : Γ ⊢[PRAAx] neg (pathChoice f M x N R v i u ≐ scalarZero)) :
    let a := pickProduct (walkMatrix f) M i u (walkData N R v x)
    Γ ⊢[PRAAx] digit R v zero ≐ zero ⋏
      (pathChoice f M x N R v i u ≐ a) ⋏ neg (a ≐ scalarZero) := by
  intro a
  ipra_cases (eq_or_ne (digit R v zero) zero) as [ok,bad] with [h]
  · have e := select_one _ scalarZero a (eqb_of_eq ok)
    exact .andI ok (.andI e (.impI (h.wk.impE (e.wk.eqTrans Prf.hyp0))))
  exact .botE _ (h.impE (select_zero _ _ _ (eqb_of_ne bad)))

#print axioms pick_product_zero
#print axioms pick_product_live
#print axioms path_choice_live

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
