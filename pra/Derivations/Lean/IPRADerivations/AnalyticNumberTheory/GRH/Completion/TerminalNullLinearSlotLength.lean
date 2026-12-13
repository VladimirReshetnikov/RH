import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotPrefix

/-! The common degree bound for one form is multiplied by the total
degree of the slot monomial. Thus all supported rows have the same width. -/

set_option autoImplicit false
set_option maxHeartbeats 1080000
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
open GaussianRationalSyntheticDivision (qone subst_qone qone_canonical)
open GaussianRationalMonicReduction (subst_singleton singleton_length singleton_evaluation evaluate_congr)
open TerminalFillingKronecker (totalDegree)
open TerminalFillingTraceLabelCounts (degreeCounts subst_degreeCounts)
open GaussianRationalPolynomialProduct (product subst_product product_length product_evaluation)
open GaussianRationalPolynomialPowers (power_length power_evaluation)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_prefix_length (M m b H A i : PTm n) :
    Γ ⊢[PRAAx] length (linearPrefix M m b H A i) ≐ succ (totalDegree A i * H) := by
  ipra_induct_upto i using [subst_length,subst_linearPrefix,totalDegree]
  · refine (congrFst (linear_prefix_zero _ _ _ _ _)).eqTrans ((singleton_length _).eqTrans ?_)
    exact (congrSucc ((congrMul (degree_zero _) (.eqRefl _)).eqTrans (zero_mul _))).eqSymm
  · ipra_step [_ih,_hi] using [subst_length,subst_linearPrefix,totalDegree]
    refine (congrFst (linear_prefix_step _ _ _ _ _ _)).eqTrans ((product_length _ _ _ _).eqTrans ?_)
    exact congrSucc ((add_mul _ _ _).eqSymm.eqTrans
      (congrMul (degree_succ _ _).eqSymm (.eqRefl _)))

theorem linear_row_length (M m N b H e : PTm n) :
    Γ ⊢[PRAAx] length (linearRow M m N b H e) ≐ succ (totalDegree (degreeCounts b e N) N * H) :=
  linear_prefix_length _ _ _ _ _ _

theorem linear_row_degree (M m N b H e d : PTm n)
    (degree : Γ ⊢[PRAAx] totalDegree (degreeCounts b e N) N ≐ d) :
    Γ ⊢[PRAAx] length (linearRow M m N b H e) ≐ succ (d * H) :=
  (linear_row_length M m N b H e).eqTrans (congrSucc (congrMul degree (.eqRefl _)))

#print axioms linear_prefix_length
#print axioms linear_row_length
#print axioms linear_row_degree

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
