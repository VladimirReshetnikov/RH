import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftSquare
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMinorLiftPoints

/-! A whole column factors as a fixed Gaussian weight times
the retained word evaluated at the chosen tuple of real grid points. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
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

theorem column_at (d D B v m Q F u : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnSumBody square) u (pairT (pw F Q) (fullData d D B v m Q)) ≐
      qmul (weight d F Q u) (MinorSite.wordValue D (points m Q u) Q B v) := by
  refine (column_sum_at _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (values D B v m Q u))
  refine Prf.eqTrans ?_ (qmul_commutative _ _)
  refine Prf.eqTrans ?_ (sum_multiply (columnBody factorBody) _ (pw F Q) (pairT u d))
  refine GaussianRationalFiniteSum.sum_congr_bounded (columnBody square) _ _ _ _ ?_
  ipra_enter [_hw] using [subst_pairT,subst_choiceProduct,subst_fullData,subst_right]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((square_at _ _ _ _ _ _ _ _).eqTrans ?_)
  refine (qmul_commutative _ _).eqTrans ?_
  exact (qmul_congr (.eqRefl _) (column_entry _ _ _ _).eqSymm).eqTrans
    (multiply_body_at _ _ _ _).eqSymm

#print axioms column_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.MinorLift
