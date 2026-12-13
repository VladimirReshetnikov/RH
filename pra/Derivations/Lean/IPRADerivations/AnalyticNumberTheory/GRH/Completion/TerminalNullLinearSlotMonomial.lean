import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullLinearSlotDeterminant
import IPRADerivations.Analysis.Polynomials.Representation.GaussianRationalRightPadding
import IPRADerivations.Analysis.Polynomials.RootFinding.Reconstruction.MonicReduction.GaussianRationalMonicReduction

/-! A coefficient followed by j zeros represents c times X^j. Pad on
the left so all terms can be added in the same descending coefficient order. -/

set_option autoImplicit false
set_option maxHeartbeats 480000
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
open GaussianRationalPolynomialBuffers (leftPad subst_leftPad pad_length pad_evaluation)
open GaussianRationalRightPadding (pad subst_pad evaluate_pad)
open GaussianRationalMonicReduction (subst_singleton singleton_length singleton_evaluation)
open GaussianRationalSyntheticCoefficientValues (qmul_recode_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def linearMonomial (c j H : PTm n) :=
  leftPad (pad (GaussianRationalMonicReduction.singleton c) j) (monus H j)
ipra_subst linearMonomial [subst_leftPad,subst_pad,subst_singleton]

theorem linear_monomial_length (c j H : PTm n) (hj : Γ ⊢[PRAAx] le j H) :
    Γ ⊢[PRAAx] length (linearMonomial c j H) ≐ succ H := by
  unfold linearMonomial
  refine (pad_length (pad (GaussianRationalMonicReduction.singleton c) j) (monus H j)).eqTrans ((congrAdd (.eqRefl _)
    ((GaussianRationalRightPadding.pad_length (GaussianRationalMonicReduction.singleton c) j).eqTrans
      (congrAdd (singleton_length c) (.eqRefl _)))).eqTrans ?_)
  refine Prf.eqTrans ?_ (congrSucc (eq_add_of_le hj).eqSymm)
  ipra_ring

theorem linear_monomial_value (c j H z : PTm n) :
    Γ ⊢[PRAAx] evaluate (linearMonomial c j H) z ≐ qmul c (power z j) := by
  unfold linearMonomial
  exact (pad_evaluation (pad (GaussianRationalMonicReduction.singleton c) j) (monus H j) z).eqTrans ((evaluate_pad (GaussianRationalMonicReduction.singleton c) z j).eqTrans
    ((qmul_congr (singleton_evaluation c z) (.eqRefl _)).eqTrans (qmul_recode_left c (power z j))))

#print axioms linear_monomial_length
#print axioms linear_monomial_value

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSubst
