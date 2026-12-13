import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSourceEvaluationInterpolateGrid

/-! Exchange the projected product with the contraction over entire raw determinant evaluations. -/

set_option autoImplicit false
set_option maxHeartbeats 690000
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

theorem projection_column (d X D m Q F u : PTm n) :
    Γ ⊢[PRAAx] inst2 (columnSumBody projectionGrid) u (pairT (pw F Q) (projectionData d X D m Q)) ≐
      qmul (MinorLift.weight d F Q u) (MinorSite.product X D (MinorLift.points m Q u) Q) := by
  refine (column_sum_at _ _ _ _).eqTrans ?_
  refine Prf.eqTrans ?_ (qmul_congr (.eqRefl _) (site_values X D m Q u))
  refine Prf.eqTrans ?_ (qmul_commutative _ _)
  refine Prf.eqTrans ?_ (sum_multiply (columnBody MinorLift.factorBody) _ (pw F Q) (pairT u d))
  refine GaussianRationalFiniteSum.sum_congr_bounded (columnBody projectionGrid) _ _ _ _ ?_
  ipra_enter [_hw] using [subst_pairT,subst_choiceProduct,subst_projectionData]
  rw [← GaussianRationalFubini.column_body_at]
  refine (column_entry _ _ _ _).eqTrans ((projection_entry _ _ _ _ _ _ _).eqTrans ?_)
  refine (qmul_commutative _ _).eqTrans ?_
  exact (qmul_congr (.eqRefl _) (column_entry _ _ _ _).eqSymm).eqTrans
    (multiply_body_at _ _ _ _).eqSymm

theorem projection_exchange (d X D m Q F : PTm n) (ok : Γ ⊢[PRAAx] MinorSite.valid D Q) :
    Γ ⊢[PRAAx] rowFirst projectionGrid (pw F Q) (pw m Q) (projectionData d X D m Q) ≐
      contraction X D Q d F m := by
  refine (GaussianRationalFubini.fubini _ _ _ _).eqTrans ?_
  refine GaussianRationalFiniteSum.sum_congr_bounded (columnSumBody projectionGrid)
    (columnSumBody grid) (pw m Q) (pairT (pw F Q) (projectionData d X D m Q))
    (pairT (MinorSource.words D Q) (parameters X D Q d F m)) ?_
  ipra_enter [_hu] with [ok] using [MinorSite.subst_valid,subst_projectionData,
    MinorSource.subst_words,subst_parameters,subst_pairT]
  rw [← GaussianRationalFubini.column_sum_body_at,← GaussianRationalFubini.column_sum_body_at]
  exact (projection_column _ _ _ _ _ _ _).eqTrans (summand _ _ _ _ _ _ _ ok).eqSymm

#print axioms projection_column
#print axioms projection_exchange

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.SourceEvaluation
