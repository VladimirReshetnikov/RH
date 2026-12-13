import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceWeights
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullVariableMatrix

/-! The coefficient summands are the fixed weights multiplied by the
actual filling entries of the derivative jet matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalJetDivisibility (coefficient subst_coefficient)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalHorner (qmul subst_qmul)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem term_at (T D Z Q d j w : PTm n) :
    Γ ⊢[PRAAx] inst2 (ImageReadout.terms weights) w (pairT j (parameters T D Z Q (succ d))) ≐
      qmul (fixed T D Z Q w) (coefficient (entry (family T D Q) w) (width D Q) d j) :=
  (ImageReadout.term_at weights _ _ _ _ _ _).eqTrans (qmul_congr (weight_at _ _ _ _ _) (.eqRefl _))

theorem real_term (T D Z Q d j w : PTm n) :
    Γ ⊢[PRAAx] fstT (inst2 (ImageReadout.terms weights) w (pairT j (parameters T D Z Q (succ d)))) ≐
      RationalArithmetic.multiply (fstT (fixed T D Z Q w))
        (fstT (coefficient (entry (family T D Q) w) (width D Q) d j)) := by
  have h := RationalGaussianEmbedding.canonical_axis_roundtrip _ (filling_coefficient_canonical
    (Γ := Γ) (entry (family T D Q) w) (succ d) (width D Q) j)
    (realInteger_coefficient _ _ _ _).andE₂
  refine (congrFst (term_at T D Z Q d j w)).eqTrans ?_
  exact (congrFst (qmul_congr (.eqRefl _) h.eqSymm)).eqTrans
    (RationalGaussianRealPart.real_product _ _)

#print axioms term_at
#print axioms real_term

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
