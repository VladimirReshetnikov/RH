import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSiteLive

/-! Use the same retained polynomial for the Gaussian evaluator and the spaced coefficient vector in the lift. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianPolynomialDeterminantTerms (cell subst_cell)
open GaussianRationalHorner (qmul subst_qmul qzero subst_qzero)
open GaussianRationalFubini (row row_entry row_sum_at)
open RetainedGaussianZeroTail (zeroTail sum_without_zero_tail)
open TerminalFillingProductAction (fillingValid subst_fillingValid subst_compactActionData subst_retainedFillingCount)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded)
open GaussianRationalTupleExpansion (rowProduct tupleSum expansion_total)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at subst_choiceData
  tupleBody tupleData tuple_body_at subst_tupleData subst_choiceProduct)
open GaussianRationalProductAlgebra (multiplyBody product_multiply product_zero_at)
open GaussianRationalSyntheticDivision (qmul_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open TerminalFillingPolynomialProduct (fillingPolynomial subst_fillingPolynomial fillingHorizon
  subst_fillingHorizon filling_polynomial_value)
open TerminalFillingDiagramGrid (subst_increasingPolynomials)
open TerminalBorderingColumns (subst_columnCount)
open TerminalSourceFamilyTable (subst_profile)
open GaussianRationalHorner (evaluate subst_evaluate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def polynomial (D s i : PTm n) :=
  fillingPolynomial (retainedFilling (tupleFamily D s) i) (radix D s) (count D s)
ipra_subst polynomial [retainedFilling,tupleFamily,Family.count,subst_columnCount,subst_profile,
  subst_increasingPolynomials,subst_fillingPolynomial]

def degree (D s i : PTm n) :=
  fillingHorizon (retainedFilling (tupleFamily D s) i) (radix D s) (count D s)
ipra_subst degree [retainedFilling,tupleFamily,Family.count,subst_columnCount,subst_profile,
  subst_increasingPolynomials,subst_fillingHorizon]

theorem right_polynomial (D Z s i : PTm n) :
    Γ ⊢[PRAAx] localRight D Z s i ≐ evaluate (polynomial D s i) (entry Z s) :=
  (filling_polynomial_value _ _ _ _).eqSymm

def evalBody : PTm 3 :=
  let t := var 2
  evaluate (polynomial (fstT t) (var 0) (var 1)) (entry (sndT t) (var 0))

theorem eval_body_at (D Z s i : PTm n) :
    Γ ⊢[PRAAx] inst3 evalBody s i (pairT D Z) ≐ evaluate (polynomial D s i) (entry Z s) := by
  ipra_eval [evalBody,subst_evaluate,subst_polynomial,subst_entry]

def wordValue (D Z Q B w : PTm n) := choiceProduct evalBody B Q w (pairT D Z)
ipra_subst wordValue

theorem word_value (X D Z Q B w : PTm n) :
    Γ ⊢[PRAAx] choiceProduct rightBody B Q w (programData X D Z) ≐ wordValue D Z Q B w := by
  refine product_congr_bounded _ _ _ _ _ ?_
  ipra_enter [hs] using [subst_choiceData,subst_programData,subst_pairT]
  rw [← GaussianRationalTupleExpansion.choice_entry,← GaussianRationalTupleExpansion.choice_entry]
  exact (choice_body_at _ _ _ _ _).eqTrans ((right_body_at _ _ _ _ _).eqTrans
    ((right_polynomial _ _ _ _).eqTrans ((choice_body_at _ _ _ _ _).eqTrans
      (eval_body_at _ _ _ _)).eqSymm))

#print axioms right_polynomial
#print axioms eval_body_at
#print axioms word_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSite
