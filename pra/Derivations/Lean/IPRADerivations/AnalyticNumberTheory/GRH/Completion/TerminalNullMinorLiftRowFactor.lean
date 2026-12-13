import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftFactors
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftSquare

/-! A row of the common transform evaluates the tuple expansion
multiplied by one output-coordinate basis weight. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 7200

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry sequence subst_sequence sequence_decode)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open GaussianRationalFubini (rowSumBody row_sum_at rowBody row_entry columnBody column_entry
  columnSumBody column_sum_at columnFirst rowFirst row column fubini subst_column subst_row)
open GaussianRationalFiniteSum (sum sum_congr_bounded sum_multiply multiplyBody multiply_body_at)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at
  subst_choiceProduct subst_choiceData tupleBody tupleData tuple_body_at subst_tupleData
  rowProduct subst_rowProduct tupleSum expansion_total)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem single (p F S H Q A l J c U D B v w u : PTm n) :
    Γ ⊢[PRAAx] inst3 square w u (fullData (fixedData p F S H Q A l J c U) D B v (succ U) Q) ≐
      qmul (basis p F S H Q A l w) (choiceProduct combinedBody (succ U) Q u (data p J c F w U D B v)) := by
  refine (square_at _ _ _ _ _ _ _ _).eqTrans ?_
  refine (qmul_congr (factor_at _ _ _ _ _ _ _ _ _ _ _ _) (.eqRefl _)).eqTrans ?_
  exact (qmul_associative _ _ _).eqTrans (qmul_congr (.eqRefl _) (split_choice _ _ _ _ _).eqSymm)

theorem row_at (p F S H Q A l J c U D B v w : PTm n) :
    Γ ⊢[PRAAx] inst2 (rowSumBody square) w (pairT (pw (succ U) Q)
      (fullData (fixedData p F S H Q A l J c U) D B v (succ U) Q)) ≐
      qmul (basis p F S H Q A l w)
        (GaussianRationalTupleExpansion.tupleSum combinedBody (succ U) Q (data p J c F w U D B v)) := by
  refine (row_sum_at _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (sum_multiply (GaussianRationalTupleExpansion.tupleBody combinedBody)
    (basis p F S H Q A l w) (pw (succ U) Q)
    (GaussianRationalTupleExpansion.tupleData (succ U) Q (data p J c F w U D B v)))
  refine GaussianRationalFiniteSum.sum_congr_bounded (rowBody square) _ _ _ _ ?_
  ipra_enter [_hu] using [subst_pairT,subst_fullData,subst_fixedData,subst_basis,
    GaussianRationalTupleExpansion.subst_tupleData,subst_data]
  rw [← GaussianRationalFubini.row_body_at]
  refine (row_entry _ _ _ _).eqTrans ((single _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).eqTrans ?_)
  exact (qmul_congr (.eqRefl _) (tuple_body_at _ _ _ _ _).eqSymm).eqTrans
    (multiply_body_at _ _ _ _).eqSymm

#print axioms single
#print axioms row_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
