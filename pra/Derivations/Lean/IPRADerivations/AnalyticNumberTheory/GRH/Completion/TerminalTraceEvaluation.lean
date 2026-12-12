import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalTraceGenerator
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalCrossPolynomial

/-! Equality of the recovered moments determines the value at
every Gaussian point. A larger coefficient buffer for the group
projection preserves the same value without requiring an exact root. -/

set_option autoImplicit false
set_option maxHeartbeats 220000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalHorner (evaluate hornerF horner_congr_entries)
open GaussianRationalMonicReduction (evaluate_congr)
open RationalPolynomialBuffersGaussianEmbedding (leftPad pad_embedded_entries)
open RationalPolynomialDeterminantTermsGaussianEmbedding (coefficients_congr)
open RationalPolynomialGaussianEmbedding (coefficients coefficients_length coefficient_lookup)
open TerminalCrossPolynomial (value transport)
open TerminalIndexedColumn (first)
open TerminalTraceGenerator (powers regular element element_length)
open TerminalTraceRecovery (moments)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def sample (A m U z : PTm n) := evaluate (coefficients (element A m U) m) z

def padded (A m U : PTm n) := leftPad (element A m U) (pred m)

ipra_subst sample
ipra_subst padded

theorem at_element (A m U z : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] value (element A m U) (pred m) z ≐ sample A m U z :=
  evaluate_congr (coefficients_congr (.eqRefl _) (Common.pos_of_one_le hm).eqSymm) (.eqRefl _)

theorem at_padded (A m U z : PTm n) (hm : Γ ⊢[PRAAx] le one m) :
    Γ ⊢[PRAAx] value (padded A m U) (pred m + pred m) z ≐ sample A m U z := by
  let C := element A m U
  let Q := coefficients C (length C)
  have len : Γ ⊢[PRAAx] length C ≐ m := element_length A m U
  have width := (congrAdd (.eqRefl (pred m)) (len.eqTrans (Common.pos_of_one_le hm))).eqTrans
    (add_succ (pred m) (pred m))
  have h := pad_embedded_entries (Γ := Γ) C (pred m)
  ipra_rw [width] at h
  have hQ : Γ ⊢[PRAAx] length Q ≐ length C := coefficients_length _ _
  have hL := (GaussianRationalPolynomialBuffers.pad_length Q (pred m)).eqTrans
    ((congrAdd (.eqRefl _) hQ).eqTrans width)
  exact (transport _ _ _ _ hL h).eqTrans ((GaussianRationalPolynomialBuffers.pad_evaluation Q (pred m) z).eqTrans
    (evaluate_congr (coefficients_congr (.eqRefl _) len) (.eqRefl _)))

theorem unique (A m U P z : PTm n)
    (rank : Γ ⊢[PRAAx] regular A m)
    (e : Γ ⊢[PRAAx] first (moments (powers A m) (element A m U) m) (moments (powers A m) P m) m) :
    Γ ⊢[PRAAx] sample A m U z ≐ evaluate (coefficients P m) z := by
  refine (congrAp3 hornerF (coefficients_length _ _) (.eqRefl _) (.eqRefl _)).eqTrans
    ((horner_congr_entries _ _ z m m ?_ (le_refl _)).eqTrans
      (congrAp3 hornerF (coefficients_length P m).eqSymm (.eqRefl _) (.eqRefl _)))
  ipra_enter [hi] with [rank,e]
  exact (coefficient_lookup _ _ _ hi).eqTrans ((TerminalTraceDual.unique _ _ _ _ _ rank e hi).eqTrans
    (coefficient_lookup _ _ _ hi).eqSymm)

#print axioms at_padded
#print axioms unique

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalTraceEvaluation
