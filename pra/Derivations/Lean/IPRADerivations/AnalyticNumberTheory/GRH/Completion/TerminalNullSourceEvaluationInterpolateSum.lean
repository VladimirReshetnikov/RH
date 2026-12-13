import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationInterpolateTuple

/-! Read the entire coordinate expansion as a sum over interpolation points at the stated agreement precision. -/

set_option autoImplicit false
set_option maxHeartbeats 620000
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
open RationalGaussianRealPart (embedBody)
open GaussianRationalSyntheticBounds (natCode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem interpolate_term (p k F S H Q A l J c U T X D w : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (rows : Γ ⊢[PRAAx] rowsAgree p k F Q J c U T X D) :
    let d := MinorLift.fixedData p F S H Q A l J c U
    Γ ⊢[PRAAx] qAgrees p k
      (inst2 (embedBody (natCode projectedTerm)) w (pairT (projectData p F S H Q A T) l))
      (inst2 (rowSumBody projectionGrid) w (pairT (pw (succ U) Q)
        (projectionData d X D (succ U) Q))) := by
  intro d
  rw [visible_body_at]
  refine q_agree_congr ((visible_congr (projected_term_at _ _ _ _ _ _ _ _ _)).eqTrans
    ((visible_mul _ _).eqTrans (qmul_commutative _ _))).eqSymm
    (projection_row p F S H Q A l J c U X D w).eqSymm ?_
  exact q_agree_mul hp (visible_integral _ _ hp) (visible_integral _ _ hp)
    (q_agree_self _ _ hp) (interpolate_tuple p k F Q J c U T X D w hp hF rows)

theorem interpolate_sum (p k F S H Q A l J c U T X D : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hF : Γ ⊢[PRAAx] le one F)
    (rows : Γ ⊢[PRAAx] rowsAgree p k F Q J c U T X D)
    (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) :
    let d := MinorLift.fixedData p F S H Q A l J c U
    Γ ⊢[PRAAx] qAgrees p k (visibleNat (projectedSum p F S H Q A T l))
      (contraction X D Q d F (succ U)) := by
  intro d
  refine q_agree_congr (visible_sum projectedTerm _ _).eqSymm
    (projection_exchange d X D (succ U) Q F ok) ?_
  refine q_agree_sum (embedBody (natCode projectedTerm)) (rowSumBody projectionGrid) p k (pw F Q)
    (pairT (projectData p F S H Q A T) l) (pairT (pw (succ U) Q) (projectionData d X D (succ U) Q))
    hp ?_
  unfold d
  ipra_enter [_hw] with [hp,hF,rows] using [subst_pairT,subst_projectData,subst_prime,subst_rowsAgree,
    MinorLift.subst_fixedData,subst_projectionData]
  rw [← GaussianRationalFubini.row_sum_body_at]
  exact interpolate_term _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp hF rows

#print axioms interpolate_term
#print axioms interpolate_sum

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
