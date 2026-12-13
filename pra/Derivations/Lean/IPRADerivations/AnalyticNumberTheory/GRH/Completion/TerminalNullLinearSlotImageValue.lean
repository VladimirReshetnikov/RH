import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotImage

/-! The summed coefficient list evaluates to substitution into the
actual polynomial. Only indices carrying a nonzero coefficient need to
have the prescribed degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1540000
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
open LeanProofs.IPRA.Foundations.GuardedTotalization (sel sel_one sel_zero)
open GaussianRationalLowCoefficientConvolution (exponentCoefficient subst_exponentCoefficient)
open GaussianRationalCoefficientScaling (scaled scaled_length evaluation_linearity subst_scaled)
open GaussianRationalSyntheticDivision (qmul_zero_left qmul_zero_right qadd_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianRationalFiniteSum (sum subst_sum)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_image_prefix_value (M m N b d P K L U z : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] linearInRange M m N U)
    (support : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift L) ⟶
      neg (exponentCoefficient (Syn.shift P) (Syn.shift K) (var 0) ≐ qzero) ⟶
      totalDegree (degreeCounts (Syn.shift b) (var 0) (Syn.shift N)) (Syn.shift N) ≐ Syn.shift d)) :
    let w := linearApply M (powerVector b z U) m N
    Γ ⊢[PRAAx] evaluate (linearImagePrefix M m N b (pw b U) d P K L) z ≐
      sum MonomialValue.terms L (pairT (MonomialValue.point w b N) (pairT P K)) := by
  dsimp only
  ipra_induct_upto L using [subst_evaluate,subst_linearImagePrefix,subst_sum,subst_pairT,
    MonomialValue.subst_point,subst_linearApply,subst_powerVector]
  · exact (evaluate_congr (linear_image_zero _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans
      ((zeros_evaluation _ _).eqTrans (GaussianRationalFiniteSum.sum_zero _ _).eqSymm)
  · ipra_step [ih,he] with [hb,h] using [subst_evaluate,subst_linearImagePrefix,subst_sum,
      subst_pairT,MonomialValue.subst_point,subst_linearApply,subst_powerVector,subst_linearInRange]
    refine (evaluate_congr (linear_image_step _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
    refine (added_evaluation _ _ _ _ (linear_image_prefix_length _ _ _ _ _ _ _ _ _)
      ((scaled_length _ _).eqTrans (homogeneous_row_length _ _ _ _ _ _ _))).eqTrans ?_
    refine Prf.eqTrans ?_ (GaussianRationalFiniteSum.sum_succ _ _ _).eqSymm
    exact qadd_congr ih ((homogeneous_row_value _ _ _ _ _ _ _ _ _ hb h
      (support.allOpen.wk.wk.impE he)).eqTrans (MonomialValue.term_at _ _ _ _ _ _).eqSymm)

theorem linear_image_value (M m N b d P K U z : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] linearInRange M m N U)
    (support : Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ K)) ⟶
      neg (exponentCoefficient (Syn.shift P) (Syn.shift K) (var 0) ≐ qzero) ⟶
      totalDegree (degreeCounts (Syn.shift b) (var 0) (Syn.shift N)) (Syn.shift N) ≐ Syn.shift d)) :
    let w := linearApply M (powerVector b z U) m N
    Γ ⊢[PRAAx] evaluate (linearImage M m N b (pw b U) d P K) z ≐ MonomialValue.value w b N P K :=
  linear_image_prefix_value _ _ _ _ _ _ _ _ _ _ hb h support

#print axioms linear_image_prefix_value
#print axioms linear_image_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
