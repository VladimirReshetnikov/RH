import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotReadout

/-! Nonzero coefficients of the direction-slot polynomial have exactly
the number of boxes of the original filling as their total degree. -/

set_option autoImplicit false
set_option maxHeartbeats 1330000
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
open GaussianRationalLowCoefficientConvolution (exponent_inside exponent_outside)
open GaussianRationalSyntheticDivision (qzero_canonical qzero_add)
open GaussianRationalPolynomialBuffers (zeros_lookup added_lookup)
open GaussianRationalCoefficientScaling (scaled_lookup)
open GaussianRationalFubini (column subst_column column_entry columnBody)
open TerminalJetDivisibility (filling_degree)
open TerminalFillingTraceLabelCounts (traceHeightSum subst_traceHeightSum)
open TerminalFillingSupportTrace (coefficientSupported)
open TerminalFillingPolynomialProduct (fillingPolynomial fillingHorizon subst_fillingPolynomial
  subst_fillingHorizon)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem linear_supported_degree (Q N S V r e : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r)
    (live : Γ ⊢[PRAAx] coefficientSupported (slotFilling N S V r) (succ (traceHeightSum V r r)) r e) :
    let d := traceHeightSum V r r
    let L := slotCount Q N
    Γ ⊢[PRAAx] totalDegree (degreeCounts (succ d) e L) L ≐ d := by
  intro d L
  have boxes := slot_boxes (Γ := Γ) N S V r
  exact (filling_degree _ _ _ _ _ live (slot_labels _ _ _ _ _ layout)
    (le_congr (.eqRefl _) boxes (le_refl _))).eqTrans boxes

theorem linear_slot_support (Q N S V r : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) :
    let d := traceHeightSum V r r
    let L := slotCount Q N
    let P := fillingPolynomial (slotFilling N S V r) (succ d) r
    let K := fillingHorizon (slotFilling N S V r) (succ d) r
    Γ ⊢[PRAAx] Fm.all (lt (var 0) (Syn.shift (succ K)) ⟶
      neg (exponentCoefficient (Syn.shift P) (Syn.shift K) (var 0) ≐ qzero) ⟶
      totalDegree (degreeCounts (Syn.shift (succ d)) (var 0) (Syn.shift L)) (Syn.shift L) ≐
        Syn.shift d) := by
  dsimp only
  ipra_enter [_he,live] with [layout] using [subst_slotLayout,subst_exponentCoefficient,
    subst_slotCount,subst_degreeCounts,subst_traceHeightSum,subst_slotFilling,subst_fillingPolynomial,
    subst_fillingHorizon,totalDegree]
  exact linear_supported_degree _ _ _ _ _ _ layout live

#print axioms linear_supported_degree
#print axioms linear_slot_support

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
