import IPRADerivations.Analysis.LinearAlgebra.Local.RationalIntegralIsometry
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadBasisSeedMetric
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexReadoutLift

/-! # Read the entire empty diagram integrally

Every rectangular block is a one-dimensional orthogonal matrix with
reduced entries. Transposing their direct sum avoids solving for an
extension from the pivot columns of the cyclic differences. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open RationalIntegralBlocks (integerRect subst_integerRect integerBlockList integer_rectBlocks
  orthogonal_singleton extend_isometry)
open RationalMatrixAlgebra
open RationalMatrixTraceAndProjectors (subst_metricGram)
open SourceCoefficientReductionCellDiagram (cellDiagram subst_cellDiagram)
open TerminalSourceFamilyTable (columns subst_columns)
open TerminalFillingProductAction (retainedFillingCount subst_retainedFillingCount)
open TerminalReferenceGram (count subst_count seed_dimensions seed_index seed_length)

variable {n : ℕ} {Γ : List (Fm PTm n)} {S s k f z B C Q r : PTm n}

namespace SpreadColumnBasis

theorem seed_block (hc : Γ ⊢[PRAAx] columns S ≐ zero)
    (ha : Γ ⊢[PRAAx] RationalFillingAction.orthogonalInputs (cellDiagram S zero zero) C (columns S))
    (hq : Γ ⊢[PRAAx] RationalDeterminantFamily.orthogonal Q k f) :
    let D := cellDiagram S zero zero
    let d := columns S
    Γ ⊢[PRAAx] integerRect (twistedTest D d C Q k f) (retainedFillingCount D d) (count D d) := by
  intro D d
  have ht := le_congr (.eqRefl _) (seed_length S (Γ := Γ)).eqSymm (le_refl one)
  have hv := occupied_valid S zero zero (seed_index _) ht
  have iso := matEq_trans (twisted_gram hv ha hq) (seed_metric hc)
  have wf : Γ ⊢[PRAAx] wellFormedRect (twistedTest D d C Q k f) (retainedFillingCount D d) (count D d) :=
    wellFormedRect_matMul _ _ _ _ _
  have dim := seed_dimensions S hc
  ipra_rw [dim.andE₁,dim.andE₂] at iso using [subst_matEq,subst_metricGram,subst_identityMat]
  dsimp only [D,d] at wf ⊢
  ipra_rw [dim.andE₁,dim.andE₂] at wf using [subst_wellFormedRect]
  ipra_rw [dim.andE₁,dim.andE₂] using [subst_integerRect]
  exact orthogonal_singleton wf iso

theorem seed_readout (hc : Γ ⊢[PRAAx] columns S ≐ zero)
    (h : Γ ⊢[PRAAx] orthogonalLists (cellDiagram S zero zero) (columns S) C Q k f r) :
    let D := cellDiagram S zero zero
    let d := columns S
    Γ ⊢[PRAAx] integerRect (readout D d C Q k f r)
      (r*retainedFillingCount D d) (r*count D d) := by
  dsimp only [readout]
  apply integer_rectBlocks
  unfold integerBlockList
  ipra_enter [hi] with [hc,h] using [subst_integerRect,subst_readList,subst_orthogonalLists,
    subst_cellDiagram,subst_columns,subst_retainedFillingCount,subst_count,subst_entry]
  ipra_scope i sh Δ shifting [S,C,Q,k,f]
  ipra_rw [readList_at (cellDiagram S' zero zero) (columns S') C' Q' k' f' hi]
    using [subst_integerRect]
  have a := orthogonal_at h hi
  exact seed_block hc a.andE₁ a.andE₂

theorem seed_integer (k : PTm n) (hc : Γ ⊢[PRAAx] columns S ≐ zero)
    (dim : Γ ⊢[PRAAx] s ≐ sumWidth S zero zero (pw (succ z) f * B)) :
    Γ ⊢[PRAAx] integerRect (unitReadout S zero zero k f z B) (readoutRows S zero zero f z B) s := by
  ipra_rw [dim] using [subst_integerRect]
  exact seed_readout hc
    (repeat_orthogonal (pw_one_le (Common.one_le_succ z) f) (partner_orthogonal S zero zero k f B))

end SpreadColumnBasis

namespace SpreadRamifiedIndex.LocalLift

open RationalDivision (reciprocal)
open RationalLocalInversion (scaleMat)
open SpreadColumnBasis (sourceConditions unitClasses unitFactors sourceBase unit_gram
  seed_integer seed_sum_metric)

theorem raw_of_integer (I : Index n) {h a b Z m : PTm n}
    (steps : Γ ⊢[PRAAx] le one (I.steps*I.b)) (hc : Γ ⊢[PRAAx] columns S ≐ zero)
    (data : Γ ⊢[PRAAx] sourceConditions S zero zero k f h a z B s)
    (int : Γ ⊢[PRAAx] integerRect (scaleMat (reciprocal b) Z m s) m s) :
    Γ ⊢[PRAAx] (fromReadout I S zero zero k f B s).rawTests I S zero zero (unitClasses S zero B)
      (unitFactors k f B) k f (sourceBase k f h) z B b Z m s := by
  have ht := le_congr (.eqRefl _) (seed_length S (Γ := Γ)).eqSymm (le_refl one)
  have dim := data.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂.andE₂
  have g := matEq_trans (unit_gram k (seed_index S) ht dim) (seed_sum_metric hc dim)
  have lift := extend_isometry int (seed_integer k hc dim) g
  exact raw_of_readout I steps data lift.andE₁
    (matEq_trans (matMul_congr_left _ _ _ _ lift.andE₂) (matMul_assoc _ _ _ _ _ _ _))

#print axioms SpreadColumnBasis.seed_integer
#print axioms raw_of_integer

end SpreadRamifiedIndex.LocalLift

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
