import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionValue
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCoordinatesLift

/-! The signed marked sum with the computed coordinate lift equals a projection after the sitewise changes of basis. -/

set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.ConciseIPRA
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open TerminalModelGuard (theory maximal)
open TerminalModelInstances (all_iff)
open TerminalModelNumerals (Generated)
open TerminalContext (Uses close)
open TerminalRateAccount (prepend item)
open HeckeColengthResidueSums (weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open HeckeColengthPackedMinor (width)
open Primes (prime)
open Valuation (val)
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open TerminalJetExponential (scales)
open RationalSupMetric (numeratorOf denominatorOf)
open RationalPrimeValuation (nonzero)
open TerminalSourceFamilyTable (horizon)
open LeanProofs.IPRA.Foundations.RuntimePermutationWords (digit subst_digit)
open GaussianRationalHorner (qmul subst_qmul)
open GaussianRationalSyntheticDivision (qmul_congr)
open GaussianRationalTupleExpansion (choiceBody choiceData choice_body_at choiceProduct
  subst_choiceProduct subst_choiceData tuple_body_at expansion_total rowProduct subst_rowProduct)
open GaussianRationalFiniteProduct (product_congr_bounded)
open GaussianRationalFiniteSum (sum sum_congr_bounded sum_multiply multiply_body_at)
open GaussianRationalFubini (column columnBody row rowBody column_entry row_entry fubini
  column_sum_at row_sum_at rowFirst columnFirst subst_column)
open GaussianReciprocalHorner (qmul_associative)
open GaussianRationalPowerAlgebra (qmul_commutative)
open RationalGaussianRealPart (embed_congr embed_sum embedBody)
open RationalGaussianEmbedding (embed embed_multiply subst_embed)

variable {Γ : List (Fm PTm 1)}

variable {M : PRAModel} {x : M.V} (a : FamilyNetwork 1) (g : Generated M x)
    (H b l : PTm 1)

include g

theorem projected_reading :
    projectedReads a.base a.Q (a.outputWeights (succ H) b l) (a.markedSamples (succ H))
      (atPoint (integerLiftBody (a.projectedLift H b l)) (var 0)) (pw a.degree a.Q) (var 0)
      ∈ theory M x := by
  rw [projectedReads,all_iff g]
  simp only [slot_inst,Fm.subst_imp,Fm.subst_eq,subst_lt,subst_embed,subst_inst2,
    GaussianRationalFubini.subst_column,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro i hi
  change lt i a.words ∈ theory M x at hi
  rw [at_point_value,slot_inst,integer_lift_body_at,projected_lift_at]
  have use := prepend hi (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) use (a.value_column (succ H) b l i (item use 0))

theorem projected_schur_at (v : PTm 1) :
    (embed (inst2 (a.schurPolynomial a.pivotMatrix (a.projectedLift H b l) (var 0)) v (var 0)) ≐
      a.projected (a.outputWeights (succ H) b l) (a.markedSamples (succ H)) v (pw a.degree a.Q))
      ∈ theory M x := by
  have ctx := prepend (a.projected_reading g H b l) (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx (a.pivot_projection _ _ _ _ _ _ (item ctx 0))

#print axioms projected_reading
#print axioms projected_schur_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
