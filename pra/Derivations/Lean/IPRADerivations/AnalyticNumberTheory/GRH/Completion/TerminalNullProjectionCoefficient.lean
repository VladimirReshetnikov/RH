import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionContract

/-! Read a source coefficient after multiplying the projected grid by the filling matrix. -/

set_option autoImplicit false
set_option maxHeartbeats 3300000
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

def projectionGrid :=
  gridSamples a.records a.fullBase (a.markedSamples (succ H)) a.base a.Q
    (a.outputWeights (succ H) b l)

def projectedCoefficient (K : PTm 3) (j : PTm 1) :=
  rowFirst (gridTimes (a.projectionGrid H b l) K j) (pw a.degree a.Q) a.fullWords (var 0 : PTm 1)

include g

theorem projection_grid_read :
    gridRead (a.projectionGrid H b l)
      (a.schurPolynomial a.pivotMatrix (a.projectedLift H b l) (var 0)) (pw a.degree a.Q)
      a.fullWords (var 0) ∈ theory M x := by
  rw [gridRead,all_iff g]
  simp only [Fm.subst_imp,Fm.subst_eq,subst_lt,subst_embed,subst_inst2,
    GaussianRationalFubini.subst_column,Syn.subst_inst_shift,Syn.subst_var,Syn.inst_zero]
  intro v _hv
  have h := grid_column (Γ := []) a.records a.fullBase (a.markedSamples (succ H)) v
    a.base a.Q (a.outputWeights (succ H) b l) (pw a.degree a.Q) (var 0 : PTm 1)
  rw [slot_inst] at h
  have ctx := prepend (a.projected_schur_at g H b l v) (by simp [Uses] : Uses (theory M x) [])
  exact close (maximal M x) ctx ((item ctx 0).eqTrans h.wk.eqSymm)

theorem projected_coefficient_at (K : PTm 3) (j : PTm 1) :
    (embed (inst2 (changeWeights a a.pivotMatrix K a.fullWords (a.projectedLift H b l) (var 0))
      j (var 0)) ≐ a.projectedCoefficient H b l K j) ∈ theory M x := by
  have ctx := prepend (a.projection_grid_read g H b l) (by simp [Uses] : Uses (theory M x) [])
  apply close (maximal M x) ctx
  have h := grid_action _ K j _ _ _ _ (item ctx 0)
  rw [slot_inst] at h
  unfold changeWeights
  rw [column_action_at,slot_inst]
  exact h

#print axioms projection_grid_read
#print axioms projected_coefficient_at

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
