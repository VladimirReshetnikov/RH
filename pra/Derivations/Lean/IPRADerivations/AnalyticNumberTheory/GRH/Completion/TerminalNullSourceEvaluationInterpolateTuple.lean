import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationInterpolateColumn

/-! Pass agreement of completed rows through the product over all sites. Integrality is used only for the embedded natural coordinates. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open Primes (prime)
open Fermat (subst_prime)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalFiniteGridIdentity (gridPoint subst_gridPoint)
open GaussianRationalFiniteSum (sum_multiply multiply_body_at)
open GaussianRationalFubini (rowSumBody row_sum_at rowBody row_entry columnBody column_entry
  columnSumBody column_sum_at columnFirst rowFirst fubini subst_column subst_row)
open GaussianRationalTupleExpansion (choiceBody choiceData choiceProduct choice_body_at
  subst_choiceProduct subst_choiceData tupleBody tupleData tuple_body_at subst_tupleData
  rowProduct subst_rowProduct tupleSum expansion_total)
open GaussianRationalPowerAlgebra (qmul_commutative)
open GaussianReciprocalHorner (qmul_associative)
open MinorLift (scalarBody scalar_at factorBody factor_at basis subst_basis
  fixedData subst_fixedData points subst_points point_at subst_left)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem row_coordinate (p k F Q J c U T X D w s : PTm n)
    (hF : Γ ⊢[PRAAx] le one F) (rows : Γ ⊢[PRAAx] rowsAgree p k F Q J c U T X D)
    (hs : Γ ⊢[PRAAx] lt s Q) :
    Γ ⊢[PRAAx] qAgrees p k
      (inst2 (visibleNat wordWeightBody) s (pairT F (pairT T w)))
      (inst2 (rowSumBody jointBody) s (pairT (succ U) (rowData p J c F w U X D))) :=
  q_agree_congr (MinorLift.visible_word_at _ _ _ _).eqSymm
    ((joint_row p J c F w U X D s).eqSymm.eqTrans (row_sum_at _ _ _ _).eqSymm)
    (rows_at _ _ _ _ _ _ _ _ _ _ _ _ rows hs (tuple_digit_bound F w s hF))

theorem interpolate_tuple (p k F Q J c U T X D w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (rows : Γ ⊢[PRAAx] rowsAgree p k F Q J c U T X D) :
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (wordWeight F T Q w))
      (GaussianRationalTupleExpansion.tupleSum jointBody (succ U) Q (rowData p J c F w U X D)) := by
  refine q_agree_congr (visible_product wordWeightBody _ _).eqSymm (expansion_total _ _ _ _) ?_
  refine q_agree_product (visibleNat wordWeightBody) (rowSumBody jointBody) p k Q
    (pairT F (pairT T w)) (pairT (succ U) (rowData p J c F w U X D)) hp ?_ ?_
  · ipra_enter [_hs] with [hp] using [subst_prime]
    simp only [inst2,subst_visibleNat]
    exact visible_integral _ _ hp
  · ipra_enter [hs] with [hF,rows] using [subst_rowsAgree,subst_rowData,subst_pairT]
    rw [← GaussianRationalFubini.row_sum_body_at]
    exact row_coordinate _ _ _ _ _ _ _ _ _ _ _ _ hF rows hs

#print axioms row_coordinate
#print axioms interpolate_tuple

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
