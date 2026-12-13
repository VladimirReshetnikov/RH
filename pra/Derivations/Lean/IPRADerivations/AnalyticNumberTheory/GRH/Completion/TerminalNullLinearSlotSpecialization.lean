import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotSupport

/-! The ordinary direction polynomial obtained from the actual slot filling
uses the same assignment as the column determinant identity. -/

set_option autoImplicit false
set_option maxHeartbeats 1480000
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

def slotImage (Y G C m Q N S V r : PTm n) :=
  let d := traceHeightSum V r r
  let b := succ d
  let F := slotFilling N S V r
  linearImage (linearMatrix Y G C m Q N) m (slotCount Q N) b (pw b (volume Q N m)) d
    (fillingPolynomial F b r) (fillingHorizon F b r)
ipra_subst slotImage [subst_traceHeightSum,subst_slotFilling,subst_linearImage,subst_linearMatrix,
  subst_slotCount,subst_volume,subst_fillingPolynomial,subst_fillingHorizon]

theorem slot_image_length (Y G C m Q N S V r : PTm n) :
    let d := traceHeightSum V r r
    Γ ⊢[PRAAx] length (slotImage Y G C m Q N S V r) ≐ succ (d * pw (succ d) (volume Q N m)) :=
  linear_image_length _ _ _ _ _ _ _ _

theorem slot_image_coefficient (Y G C m Q N S V r j : PTm n) :
    let d := traceHeightSum V r r
    let b := succ d
    let H := pw b (volume Q N m)
    let F := slotFilling N S V r
    let K := fillingHorizon F b r
    Γ ⊢[PRAAx] exponentCoefficient (slotImage Y G C m Q N S V r) (d*H) j ≐
      column linearGrid j (succ K) (linearImageData (linearMatrix Y G C m Q N) m
        (slotCount Q N) b H d (fillingPolynomial F b r) K) :=
  linear_image_coefficient _ _ _ _ _ _ _ _ _

theorem slot_image_value (Y G C m Q N S V r z : PTm n)
    (layout : Γ ⊢[PRAAx] slotLayout Q N S V r) :
    let b := succ (traceHeightSum V r r)
    let F := slotFilling N S V r
    let x := powerVector b z (volume Q N m)
    let w := assignment (sites x Q N m) Y G C m Q N
    Γ ⊢[PRAAx] evaluate (slotImage Y G C m Q N S V r) z ≐
      MonomialValue.value w b (slotCount Q N) (fillingPolynomial F b r) (fillingHorizon F b r) := by
  intro b F x w
  have h := linear_image_value (linearMatrix Y G C m Q N) m (slotCount Q N) b
    (traceHeightSum V r r) (fillingPolynomial F b r) (fillingHorizon F b r)
    (volume Q N m) z (Common.one_le_succ _) (linear_in_range Y G C m Q N)
    (linear_slot_support Q N S V r layout)
  refine h.eqTrans ?_
  ipra_rw [linear_assignment x Y G C m Q N] using [MonomialValue.subst_value]

#print axioms slot_image_length
#print axioms slot_image_coefficient
#print axioms slot_image_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
