import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceWeight
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceMask

/-! Move all invalid-word masking to the fixed scalar. The evaluation axis
now uses one polynomial family at every point, including padded rows. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorAxis (setup subst_setup)
open MinorSite (sumBody sumData subst_sumData sum_body_at subst_valid)
open TerminalFillingPolynomialRows (rowPolynomial subst_rowPolynomial)
open GaussianRationalHorner (qmul subst_qmul qzero evaluate subst_evaluate)
open GaussianRationalSyntheticDivision (qmul_congr qmul_zero_left qmul_zero_right)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem summand (T D Z Q b z w : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) (hw : Γ ⊢[PRAAx] lt w (words D Q)) :
    Γ ⊢[PRAAx] inst2 sumBody w (sumData (active T D Q b z) D Z Q) ≐
      qmul (evaluate (rowPolynomial (family T D Q) b (width D Q) w) z) (scalar D Z Q w) := by
  refine (sum_body_at _ _ _ _ _).eqTrans ?_
  let B := retainedBase D Q
  ipra_cases (eq_or_ne (firstRejected Q B D w) Q) as [yes,no] with [h,ok,hw]
  · have fit := retained_of_end _ _ _ _ yes
    exact qmul_congr (word_polynomial T D Q w b z h ok fit hw) (scalar_good D Z Q w fit).eqSymm
  · have bad : _ ⊢[PRAAx] neg (retainedFits Q B D w) :=
      .impI (.impE no.wk (first_rejected_end _ _ _ _ Prf.hyp0))
    exact ((qmul_congr (weight_bad _ _ _ _ _ bad) (.eqRefl _)).eqTrans (qmul_zero_left _)).eqTrans
      ((qmul_congr (.eqRefl _) (scalar_bad _ _ _ _ bad)).eqTrans (qmul_zero_right _)).eqSymm

#print axioms summand

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
