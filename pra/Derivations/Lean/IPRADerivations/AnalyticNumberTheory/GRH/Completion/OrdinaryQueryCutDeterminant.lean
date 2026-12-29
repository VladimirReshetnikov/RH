import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCutGeometry
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalSlotProductTests
import IPRADerivations.Core.Conjunction

/-! # Ordinary cut determinants from products on the original spans

Each side tests products of the two compressed operators on its own
span. The inclusion and retraction do not have to occur between the
individual powers. The guard handles the marked projector, while the
placements, line relation and radical row decomposition remain inputs. -/

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open ModularArithmetic.ColumnFrames.PrimaryFamily (radicalGram)
open OrdinaryInvolutionQueryRule (Request)
open RationalArgmin (rationalEq)
open RationalEqualizerTrace (cutSystem cutComparison cutDepth_le restrict_inclusion
  cutComparison_of_adjoint cut_determinants_of_mixed)
open RationalIndependentColumns (selectedRank imageOperator)
open RationalInvariantSubspace (restrict)
open RationalMatrixAlgebra (matMul)
open RationalMetricTraceInequalities (scaledAdjoint)
open RationalProjectedEnergy.Regular (Span lifts slotProductRows mixedTests_of_slotProducts)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} (q : Request) (w w' : RegularWitness)
  {G A T S e c C D E F m δ : PTm 1}

theorem cutPlacement_lifts (h : Γ ⊢[PRAAx] cutPlacement q w G A T C D m) :
    let r := (markedProjection q w).span.target
    Γ ⊢[PRAAx] lifts A T C D (restrict C D A m r) (restrict C D T m r) m r := by
  ipra_obtain ⟨ret,_,ca,ct,_⟩ := h
  exact ipra_and [ret,restrict_inclusion ret ca,restrict_inclusion ret ct]

def cutProductRows (A T C D E F m : PTm 1) :=
  let a := (markedProjection q w).span
  let b := (markedProjection q w').span
  let r := a.target
  let s := b.target
  slotProductRows Span.actions Span.actions a.q a.p a.d a.f (radicalGram a.q a.d)
    (restrict C D A m r) (restrict C D T m r) (restrict E F A m s) (restrict E F T m s)
    r s a.actionCode b.actionCode (succ (((m*m)*(m*m))*two)) (m*m)

theorem query_cut_of_product_rows
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (h : Γ ⊢[PRAAx] cutSystem G A T S e c m)
    (adj : Γ ⊢[PRAAx] scaledAdjoint G T S δ m)
    (u : Γ ⊢[PRAAx] cutPlacement q w G A T C D m)
    (v : Γ ⊢[PRAAx] cutPlacement q w' G A T E F m)
    (rows : Γ ⊢[PRAAx] cutProductRows q w w' A T C D E F m) :
    Γ ⊢[PRAAx] cutComparison G A T S e c (transportedMark q w C D m)
      (transportedMark q w' E F m) m (succ (((m*m)*(m*m))*two)) := by
  ipra_obtain ⟨gs,gp,_⟩ := h
  have p := query_cut_mark q w guard gs gp adj u
  have r := query_cut_mark q w' guard gs gp adj v
  have t := mixedTests_of_slotProducts (query_slot_comparison q w w' guard) rows
    (cutPlacement_lifts q w u) (cutPlacement_lifts q w' v)
  exact cutComparison_of_adjoint h p.andE₁ r.andE₁ p.andE₂ r.andE₂ adj (cutDepth_le A m) t

theorem query_cut_determinants_of_product_rows
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (h : Γ ⊢[PRAAx] cutSystem G A T S e c m)
    (adj : Γ ⊢[PRAAx] scaledAdjoint G T S δ m)
    (u : Γ ⊢[PRAAx] cutPlacement q w G A T C D m)
    (v : Γ ⊢[PRAAx] cutPlacement q w' G A T E F m)
    (rows : Γ ⊢[PRAAx] cutProductRows q w w' A T C D E F m) :
    let X := matMul e (transportedMark q w C D m) m m m
    let Y := matMul e (transportedMark q w' E F m) m m m
    let k := selectedRank G X m m
    let r := selectedRank G Y m m
    Γ ⊢[PRAAx] k ≐ r ⋏ rationalEq (determinant (imageOperator G X A m) k)
      (determinant (imageOperator G Y A m) r) :=
  cut_determinants_of_mixed (query_cut_of_product_rows q w w' guard h adj u v rows)

#print axioms cutPlacement_lifts
#print axioms query_cut_of_product_rows
#print axioms query_cut_determinants_of_product_rows

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
