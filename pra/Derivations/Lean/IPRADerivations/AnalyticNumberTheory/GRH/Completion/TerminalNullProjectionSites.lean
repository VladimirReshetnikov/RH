import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullProjectionRead

/-! Read each site of the replay table separately at the chosen marking digit. -/

set_option autoImplicit false
set_option maxHeartbeats 2600000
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
open LeanProofs.IPRA.Foundations.SequenceComposition (subst_length)
open TerminalSourceFamilyTable (subst_profile)
open TerminalSourceFamilyRowBounds (subst_familyAt)
open TerminalSourceRawFibreMarking (subst_rawFibreMarking)
open TerminalBorderingColumns (subst_columnCount)

variable {Γ : List (Fm PTm 1)}

variable (a : FamilyNetwork 1) (H : PTm 1)

def replayFactors : PTm 3 :=
  let x : PTm 3 := var 2
  let f := tupleFamily (inst1 a.records x) (var 0)
  let V := replayTable (inst1 a.p x) (inst1 a.degree x) (inst1 a.S x) (inst1 H x) (inst1 a.m x)
    (inst1 a.J x) (inst1 a.directions x) (inst1 a.marks x) (inst1 a.counts x)
    (inst1 a.forward x) (inst1 a.inverse x) (inst1 a.edges x) (inst1 a.N x) (inst1 a.r x) (var 0)
  transportTerm (inst1 a.p x) (inst1 a.degree x) (inst1 a.S x) (inst1 H x) V
    f.diagram f.marking f.fibres f.count f.size (var 1)

theorem replay_factor_at {n : ℕ} (s j x : PTm n) :
    let f := tupleFamily (inst1 a.records x) s
    let V := replayTable (inst1 a.p x) (inst1 a.degree x) (inst1 a.S x) (inst1 H x) (inst1 a.m x)
      (inst1 a.J x) (inst1 a.directions x) (inst1 a.marks x) (inst1 a.counts x)
      (inst1 a.forward x) (inst1 a.inverse x) (inst1 a.edges x) (inst1 a.N x) (inst1 a.r x) s
    inst3 (a.replayFactors H) s j x =
      transportTerm (inst1 a.p x) (inst1 a.degree x) (inst1 a.S x) (inst1 H x) V
        f.diagram f.marking f.fibres f.count f.size j := by
  simp only [replayFactors,inst3,tupleFamily,Family.marking,Family.count,Family.members,Family.size,
    subst_replayTable,subst_transportTerm,subst_profile,subst_columnCount,subst_length,subst_familyAt,
    subst_rawFibreMarking,subst_entry,subst_fstT,subst_sndT,subst_inst1,Syn.subst_var,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]

theorem replay_factors_read (i : PTm 1) (hi : Γ ⊢[PRAAx] lt i a.words) :
    Γ ⊢[PRAAx] factorRead (a.replayFactors H) a.base a.Q (entry (a.factors H) i) i (var 0) := by
  unfold factors
  change Γ ⊢[PRAAx] lt i (pw a.base a.Q) at hi
  ipra_enter [hs] with [hi] using [subst_entry,subst_tupleRows,subst_digit]
  rw [replay_factor_at]
  have eq (z : PTm 1) : inst1 z (var 1 : PTm 2) = Syn.subst (fun i => var i.succ) z := by
    unfold inst1
    congr 1
    funext i
    fin_cases i
    rfl
  simp only [eq]
  exact tuple_rows_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hi hs

#print axioms replay_factor_at
#print axioms replay_factors_read

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
