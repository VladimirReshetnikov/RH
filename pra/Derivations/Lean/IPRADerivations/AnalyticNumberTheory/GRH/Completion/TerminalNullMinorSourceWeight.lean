import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceLeft
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorSourceFamily

/-! For a retained word, the network weight at a sample point is exactly
the specialization of its single combined filling polynomial. -/

set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open MinorAxis (setup subst_setup actions subst_actions)
open MinorSite (subst_valid wordWeight subst_wordWeight programData subst_programData leftBody)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at subst_choiceData
  subst_choiceProduct)
open GaussianRationalFiniteProduct (qprod subst_qprod product_congr_bounded product_zero product_succ)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open TerminalFillingPolynomialRows (rowPolynomial)
open GaussianRationalHorner (evaluate)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def active (T D Q b z : PTm n) := actions (sample T Q b z) D Q
ipra_subst active

def partialWeight (T D Q B w b z k : PTm n) :=
  choiceProduct leftBody B k w (programData (active T D Q b z) D zero)
ipra_subst partialWeight

theorem partial_succ (T D Q B w b z s : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) (fit : Γ ⊢[PRAAx] retainedFits Q B D w)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] partialWeight T D Q B w b z (succ s) ≐
      qmul (partialWeight T D Q B w b z s) (atBlock T D B w b z s) :=
  (product_succ (choiceBody leftBody) s (choiceData B w (programData (active T D Q b z) D zero))).eqTrans (qmul_congr (.eqRefl _) ((choice_body_at _ _ _ _ _).eqTrans
    ((MinorSite.left_body_at (active T D Q b z) D zero s _).eqTrans (local_block T D Q B w b z s h ok fit hs))))

theorem partial_value (T D Q B w b z K : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) (fit : Γ ⊢[PRAAx] retainedFits Q B D w)
    (hK : Γ ⊢[PRAAx] le K Q) :
    Γ ⊢[PRAAx] partialWeight T D Q B w b z K ≐ atRow T D B w b z K := by
  ipra_induct_upto K using [subst_partialWeight,subst_atRow]
  · exact (product_zero _ _).eqTrans (at_zero _ _ _ _ _ _).eqSymm
  · ipra_step [ih,hs] with [h,ok,fit,hK] using [subst_partialWeight,subst_atRow,
      subst_setup,subst_valid,subst_retainedFits]
    exact (partial_succ _ _ _ _ _ _ _ _ h ok fit (lt_of_lt_of_le hs hK)).eqTrans
      ((qmul_congr ih (.eqRefl _)).eqTrans (at_succ _ _ _ _ _ _ _).eqSymm)

theorem word_polynomial (T D Q w b z : PTm n) (h : Γ ⊢[PRAAx] setup T D Q)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) (fit : Γ ⊢[PRAAx] retainedFits Q (retainedBase D Q) D w)
    (hw : Γ ⊢[PRAAx] lt w (words D Q)) :
    Γ ⊢[PRAAx] MinorSite.wordWeight (active T D Q b z) D Q (retainedBase D Q) w ≐
      evaluate (rowPolynomial (family T D Q) b (width D Q) w) z :=
  (MinorSite.weight_live _ _ _ _ _ fit).eqTrans ((partial_value T D Q _ w b z Q h ok fit
    (le_refl Q)).eqTrans (row_value T D Q w b z hw).eqSymm)

#print axioms partial_succ
#print axioms partial_value
#print axioms word_polynomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorSource
