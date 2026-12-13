import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotSource
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableValue

/-! Retain exactly the rows of a prescribed total degree. This places
every polynomial in the same width and leaves each supported contribution
unchanged after scaling by the original coefficient. -/

set_option autoImplicit false
set_option maxHeartbeats 1360000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def homogeneousRow (M m N b H e d : PTm n) :=
  sel (eqb (totalDegree (degreeCounts b e N) N) d)
    (linearRow M m N b H e) (zeros (succ (d*H)))
ipra_subst homogeneousRow [sel,totalDegree,subst_degreeCounts,subst_linearRow,subst_zeros]

theorem homogeneous_row_length (M m N b H e d : PTm n) :
    Γ ⊢[PRAAx] length (homogeneousRow M m N b H e d) ≐ succ (d*H) := by
  ipra_cases (eq_or_ne (totalDegree (degreeCounts b e N) N) d) as [ok,bad]
  · exact (congrFst (sel_one (eqb_of_eq ok))).eqTrans (linear_row_degree _ _ _ _ _ _ _ ok)
  · exact (congrFst (sel_zero (eqb_of_ne bad))).eqTrans (zeros_length _)

theorem homogeneous_row_value (M m N b e d U z c : PTm n)
    (hb : Γ ⊢[PRAAx] le one b) (h : Γ ⊢[PRAAx] linearInRange M m N U)
    (support : Γ ⊢[PRAAx] neg (c ≐ qzero) ⟶ totalDegree (degreeCounts b e N) N ≐ d) :
    let w := linearApply M (powerVector b z U) m N
    Γ ⊢[PRAAx] evaluate (scaled (homogeneousRow M m N b (pw b U) e d) c) z ≐
      qmul (MonomialValue.monomial w b N e) c := by
  intro w
  refine (evaluation_linearity _ _ _).eqTrans ((qmul_commutative _ _).eqTrans ?_)
  ipra_cases (eq_or_ne c qzero) as [zero,live] with [hb,h,support]
  · exact (qmul_congr (.eqRefl _) zero).eqTrans ((qmul_zero_right _).eqTrans
      ((qmul_congr (.eqRefl _) zero).eqTrans (qmul_zero_right _)).eqSymm)
  · exact qmul_congr ((evaluate_congr (sel_one (eqb_of_eq (support.impE live))) (.eqRefl _)).eqTrans
      (linear_row_value _ _ _ _ _ _ _ hb h)) (.eqRefl _)

#print axioms homogeneous_row_length
#print axioms homogeneous_row_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
