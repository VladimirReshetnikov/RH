import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryTableDeterminant
import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalProjectedMomentModels

/-! # Compare ordinary determinants one correspondence at a time

A pair of coarse matrices is tested at degree one using an auxiliary
cut. At an arithmetic model point the cut may be chosen after fixing
the target degree and the individual pair in its approximating list.
Only the two coarse marked spaces remain fixed throughout. -/

set_option autoImplicit false
set_option maxHeartbeats 4900000
set_option maxRecDepth 54000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (theory of_derivation)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open OrdinaryInvolutionQueryRule (Request)
open RationalArgmin (rationalEq)
open RationalCyclicAction (restricted projectedTrace traceApproximation determinants_of_approximations)
open RationalEqualizerTrace (meanRestriction)
open RationalIndependentColumns (coordinates restricted_idempotent)
open RationalOrthogonalBasis (absorbBasis)
open RationalProjectedEnergy.Regular (trace_of_generatorRows)
open RationalProximity (separationScale)
open RationalScalarDeterminantGaussianEmbedding (determinant)
open SpreadRamifiedIndex (RegularWitness)

variable {Γ : List (Fm PTm 1)} {M : PRAModel} {t : M.V}
  (q : Request) (w w' : RegularWitness)

theorem query_test_restricted (H : PTm 2) (i x : PTm 1)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let a := markedProjection q w
    let e := a.span
    let P := a.maps.projector
    let J := absorbBasis e.metric zero P e.target zero e.target
    let L := coordinates e.metric P e.target e.target a.columns
    Γ ⊢[PRAAx] restricted (a.testOperator H i x) P J L (a.projectedTest H i x) e.target a.columns := by
  let a := markedProjection q w
  have fields := query_span_fields q w.projection.span guard
  have hq := fields.andE₁.andE₁
  have hp := fields.andE₂.andE₁
  have p := query_marked_orthogonal q w guard
  exact restricted_idempotent p.andE₁ (a.span.laws hq hp).andE₂.andE₂.andE₁ p.andE₂.andE₁
    (a.first.commute_pair_action a.second (a.span.operator_preserves H i x hq hp))

def coarsePair (Ω : Set (Fm PTm 1)) (A B : PTm 1) : Prop :=
  let a := markedProjection q w
  let b := markedProjection q w'
  ∃ (u v : RegularWitness) (U V C D E F : PTm 2)
    (K T S e K' T' S' e' c δ X L Y R N x y z d g f : PTm 1),
    let l := markedProjection q u
    let r := markedProjection q v
    queryGenerator q u K T S e c δ ∈ Ω ∧ queryGenerator q v K' T' S' e' c δ ∈ Ω ∧
    meanRestriction K e l.maps.projector l.span.target A a.maps.projector X L a.span.target ∈ Ω ∧
    meanRestriction K' e' r.maps.projector r.span.target B b.maps.projector Y R b.span.target ∈ Ω ∧
    queryTableComparison q u v U V C D E F K T K' T' N x y z d g f ∈ Ω

theorem coarsePair.trace {A B : PTm 1} (guard : q.supplyGuard q.tailOrder ∈ theory M t)
    (h : coarsePair q w w' (theory M t) A B) :
    let a := markedProjection q w
    let b := markedProjection q w'
    (projectedTrace A a.maps.projector a.span.target one ≐
      projectedTrace B b.maps.projector b.span.target one) ∈ theory M t := by
  intro a b
  obtain ⟨u,v,U,V,C,D,E,F,K,T,S,e,K',T',S',e',c,δ,X,L,Y,R,N,x,y,z,d,g,f,left,right,l,r,cmp⟩ := h
  ipra_derive [guard,left,right,l,r,cmp]
  have rows := query_shiftedRows_of_tables q u v U V C D E F one guard left right cmp
  exact trace_of_generatorRows left.andE₁ right.andE₁
    (query_generator_mark q u guard left) (query_generator_mark q v guard right)
    (query_slot_comparison q u v guard) l r (query_generatorRows_of_shifted q u v guard rows)
    (le_refl one)

def correspondenceApproximation (Ω : Set (Fm PTm 1)) (A B i : PTm 1) : Prop :=
  let a := markedProjection q w
  let b := markedProjection q w'
  let P := a.maps.projector
  let Q := b.maps.projector
  let D := separationScale (projectedTrace A P a.span.target i) (projectedTrace B Q b.span.target i)
  ∃ (U V c : PTm 2) (N x y z : PTm 1),
    (∀ j : PTm 1, lt j N ∈ Ω → coarsePair q w w' Ω (inst2 U j x) (inst2 V j y)) ∧
    traceApproximation c U N z x A P a.span.target i D ∈ Ω ∧
    traceApproximation c V N z y B Q b.span.target i D ∈ Ω

theorem query_determinants_of_correspondences (H J : PTm 2) (i j x y : PTm 1)
    (guard : q.supplyGuard q.tailOrder ∈ theory M t)
    (h : ∀ k : PTm 1, le k (markedProjection q w).columns ∈ theory M t →
      correspondenceApproximation q w w' (theory M t)
        ((markedProjection q w).testOperator H i x) ((markedProjection q w').testOperator J j y) k) :
    let a := markedProjection q w
    let b := markedProjection q w'
    (a.columns ≐ b.columns ⋏ rationalEq (determinant (a.projectedTest H i x) a.columns)
      (determinant (b.projectedTest J j y) b.columns)) ∈ theory M t := by
  intro a b
  have l := of_derivation (ipra_uses [guard]) (query_test_restricted q w H i x Prf.hyp0)
  have r := of_derivation (ipra_uses [guard]) (query_test_restricted q w' J j y Prf.hyp0)
  refine determinants_of_approximations l r ?_
  intro k hk
  obtain ⟨U,V,c,N,s,p,z,rows,u,v⟩ := h k hk
  exact ⟨U,V,c,N,s,p,z,fun m hm => coarsePair.trace q w w' guard (rows m hm),u,v⟩

#print axioms query_test_restricted
#print axioms coarsePair.trace
#print axioms query_determinants_of_correspondences

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
