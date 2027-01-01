import IPRADerivations.Analysis.LinearAlgebra.Fillings.GaussianLabelEvaluation
import IPRADerivations.Analysis.LinearAlgebra.Fillings.TerminalNullVariableAppend

/-! The product in a determinant term reads the selected variables of its Kronecker monomial. -/

set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (subst_entry)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit digit_bound)
open TerminalFillingKronecker (labelRange subst_labelRange)
open TerminalFillingPolynomialMinor (termAddress subst_termAddress term_address_succ term_address_zero
  selectedLabelWord subst_selectedLabelWord selected_label_at)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiniteProduct (qprod subst_qprod product_zero product_succ)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianScalarDeterminant (factorBody factorData subst_factorData factor_body_at rawProduct)
open MinorSubst (evaluation evaluation_at subst_evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem selected_bound (E m u N i : PTm n)
    (h : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m u m) m N)
    (hi : Γ ⊢[PRAAx] lt i m) :
    Γ ⊢[PRAAx] lt (cell E (digit m u i) i) N := by
  refine lt_congr (selected_label_at E m u m i hi) (.eqRefl _) ?_
  ipra_elim h at i with [hi] using [labelRange,subst_selectedLabelWord,subst_entry]

theorem initial_labels (E m u q N : PTm n)
    (bounds : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m u m) m N)
    (hq : Γ ⊢[PRAAx] le q m) :
    Γ ⊢[PRAAx] labelRange (selectedLabelWord E m u q) q N := by
  unfold labelRange
  ipra_enter [hi] with [bounds,hq] using [subst_labelRange,subst_selectedLabelWord]
  have hm := lt_of_lt_of_le hi hq
  exact lt_congr (selected_label_at _ _ _ _ _ hi).eqSymm (.eqRefl _) (selected_bound _ _ _ _ _ bounds hm)

theorem raw_product (w T N E m u : PTm n)
    (bounds : Γ ⊢[PRAAx] labelRange (selectedLabelWord E m u m) m N)
    (hm : Γ ⊢[PRAAx] le m T) :
    Γ ⊢[PRAAx] rawProduct (evaluation w E m) m u ≐
      monomial w (succ T) N (termAddress E (succ T) m u m) := by
  unfold rawProduct
  suffices aux : ∀ i, (Γ ⊢[PRAAx] le i m) →
      (Γ ⊢[PRAAx] qprod factorBody i (factorData (evaluation w E m) m u) ≐
        monomial w (succ T) N (termAddress E (succ T) m u i)) from aux m (le_refl _)
  intro i hi
  ipra_induct_upto i using [subst_qprod,subst_factorData,subst_evaluation,subst_monomial,subst_termAddress]
  · exact (product_zero _ _).eqTrans ((monomial_congr (term_address_zero _ _ _ _)).eqTrans
      (monomial_zero _ _ _)).eqSymm
  · ipra_step [ih,hj] with [bounds,hm,hi] using [subst_qprod,subst_factorData,subst_evaluation,
      subst_monomial,subst_termAddress,subst_labelRange,subst_selectedLabelWord]
    have hq := lt_of_lt_of_le hj hi
    have hr := initial_labels _ _ _ _ _ bounds (le_of_lt hq)
    have label := selected_bound _ _ _ _ _ bounds hq
    refine (product_succ _ _ _).eqTrans ((qmul_congr ih ((factor_body_at _ _ _ _).eqTrans
      (evaluation_at _ _ _ _ _ (digit_bound _ _ _ hq) hq))).eqTrans ?_)
    exact (append_power _ _ _ _ _ _ _ _ hr label (lt_of_lt_of_le hq hm)).eqSymm.eqTrans
      (monomial_congr (term_address_succ _ _ _ _ _).eqSymm)

#print axioms selected_bound
#print axioms initial_labels
#print axioms raw_product

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MonomialValue
