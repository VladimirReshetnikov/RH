import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotFactor

/-! The explicit product of coefficient lists evaluates to the slot
monomial after the linear substitution at a full Kronecker vector. -/

set_option autoImplicit false
set_option maxHeartbeats 1380000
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
open GaussianTranslatedNonconstant (recode_eq)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_prefix_value (M m b H A w e N z : PTm n)
    (h : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift N) ⟶
      evaluate (linearPower (Syn.shift M) (Syn.shift m) (Syn.shift b) (Syn.shift H)
        (Syn.shift A) (var 0)) (Syn.shift z) ≐
      inst2 MonomialValue.digitBody (var 0) (pairT (Syn.shift w) (pairT (Syn.shift b) (Syn.shift e))))) :
    Γ ⊢[PRAAx] evaluate (linearPrefix M m b H A N) z ≐ MonomialValue.monomial w b N e := by
  ipra_induct_upto N using [subst_evaluate,subst_linearPrefix,MonomialValue.subst_monomial]
  · refine (evaluate_congr (linear_prefix_zero _ _ _ _ _) (.eqRefl z)).eqTrans ?_
    exact (singleton_evaluation qone z).eqTrans ((recode_eq _ qone_canonical).eqTrans
      (GaussianRationalFiniteProduct.product_zero _ _).eqSymm)
  · ipra_step [ih,hi] using [subst_evaluate,subst_linearPrefix,MonomialValue.subst_monomial]
    refine (evaluate_congr (linear_prefix_step _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (product_evaluation _ _ _ _ _ (linear_prefix_length _ _ _ _ _ _)
      (power_length _ _ _)).eqTrans ?_
    exact (qmul_congr ih (h.allOpen.wk.wk.impE hi)).eqTrans
      (GaussianRationalFiniteProduct.product_succ _ _ _).eqSymm

theorem linear_row_value (M m N b e U z : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] linearInRange M m N U) :
    Γ ⊢[PRAAx] evaluate (linearRow M m N b (pw b U) e) z ≐
      MonomialValue.monomial (linearApply M (powerVector b z U) m N) b N e := by
  refine linear_prefix_value _ _ _ _ _ _ _ _ _ ?_
  ipra_enter [hi] with [hb] using [subst_evaluate,subst_linearPower,subst_degreeCounts,subst_linearApply,
    subst_powerVector,subst_inst2,subst_pairT]
  exact linear_power_value _ _ _ _ _ _ _ _ hb hi (h.allOpen.wk.impE hi)

#print axioms linear_prefix_value
#print axioms linear_row_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
