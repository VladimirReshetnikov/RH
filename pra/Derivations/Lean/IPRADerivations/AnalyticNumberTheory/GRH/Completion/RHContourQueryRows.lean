import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourQuery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourMellinWindow
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.EndpointDecayHarmonic

/-! The extra vertex fields are invisible to the arithmetic prefix,
the node logarithm and the signed Mellin weight. The prefix proof
compares the original bounded sum term by term. -/

set_option autoImplicit false
set_option maxHeartbeats 180000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryRows

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderDyadicLaplaceQuadrature (Grid nodeDen nodeNum integerCutoff meshScale)
open GaussianRationalSyntheticDivision (qsub_congr qmul_congr qadd_congr)
open PrimeRemainderGeometricHinge (arithmeticCoefficient)
open PrimeRemainderHarmonicBound (SmoothingData)
open PrimeRemainderMellinPrimeRows (sourceMass normalizedPrefix panelMass)
open PrimeRemainderRationalCutoffMonotonicity (numerator body_at)
open RHContourMellinWindow (weight logNode)
open RHContourQuery (same sameSource)
open WindowBridgeNode (prefixShare)
open WindowBridgeSum (prefix_body_at)

variable {n : ℕ} {Γ : List (Fm PTm n)}

ipra_subst normalizedPrefix [numerator,panelMass,sourceMass,SignedGammaWindowSelection.Grid.subst_scalarAt]
ipra_subst PrimeRemainderDyadicCutoffBound.rightCutoff [quo]

theorem arithmetic (s : SmoothingData) (x y i : PTm n) (h : Γ ⊢[PRAAx] sameSource s x y) :
    Γ ⊢[PRAAx] inst2 (arithmeticCoefficient s) i x ≐ inst2 (arithmeticCoefficient s) i y := by
  rw [EndpointDecayHarmonic.coefficient_at,EndpointDecayHarmonic.coefficient_at]
  unfold sameSource at h
  ipra_rcases h as ⟨twist,modulus,cut,mesh,horizon⟩
  ipra_congr! with [twist,modulus,mesh,horizon,cut]

theorem numerator_eq (s : SmoothingData) (x y N a b : PTm n) (h : Γ ⊢[PRAAx] sameSource s x y) :
    Γ ⊢[PRAAx] numerator (arithmeticCoefficient s) N a b x ≐
      numerator (arithmeticCoefficient s) N a b y := by
  apply sum_congr_bounded
  ipra_enter [_hi] with [h] using [PrimeRemainderRationalCutoffMonotonicity.subst_parameters]
  ipra_scope i sh Δ shifting [x,y,a,b]
  exact (body_at (arithmeticCoefficient s) i one a' b' x').eqTrans
    ((congrMul (.eqRefl _) (congrMul (arithmetic s x' y' i h) (.eqRefl _))).eqTrans
      (body_at (arithmeticCoefficient s) i one a' b' y').eqSymm)

theorem prefix_eq (s : SmoothingData) (x y a b k : PTm n) (h : Γ ⊢[PRAAx] sameSource s x y) :
    Γ ⊢[PRAAx] normalizedPrefix s a b k x ≐ normalizedPrefix s a b k y := by
  have eq := numerator_eq s x y (succ k) a b h
  unfold sameSource at h
  ipra_rcases h as ⟨_,_,cut,_,horizon⟩
  unfold normalizedPrefix panelMass sourceMass
  ipra_congr! with [eq,cut,horizon]

theorem denominator (g : Grid) (x y : PTm n) (h : Γ ⊢[PRAAx] same g x y) :
    Γ ⊢[PRAAx] nodeDen g x ≐ nodeDen g y :=
  congrAp2 powF h.andE₂.andE₂.andE₁ (.eqRefl two)

theorem node (g : Grid) (x y i : PTm n) (h : Γ ⊢[PRAAx] same g x y) :
    Γ ⊢[PRAAx] nodeNum g i x ≐ nodeNum g i y :=
  congrAdd (denominator _ _ _ h) (congrAdd h.andE₂.andE₁ (.eqRefl i))

theorem share (g : Grid) (x y i : PTm n) (h : Γ ⊢[PRAAx] same g x y) :
    Γ ⊢[PRAAx] prefixShare g i x ≐ prefixShare g i y := by
  unfold prefixShare
  refine (prefix_eq g.source x y _ _ _ h.andE₁).eqTrans ?_
  unfold integerCutoff
  ipra_congr! with [node g x y i h,denominator g x y h]

theorem log (g : Grid) (x y i : PTm n) (h : Γ ⊢[PRAAx] same g x y) :
    Γ ⊢[PRAAx] logNode g i x ≐ logNode g i y := by
  have hz := h.andE₁.andE₂.andE₂.andE₂.andE₂
  have hc := h.andE₂.andE₂.andE₁
  have hl := h.andE₂.andE₂.andE₂
  unfold logNode meshScale
  ipra_congr! with [node g x y i h,denominator g x y h,hl,hc,hz] using
    [PrimeRemainderDyadicLaplaceLogNode.logPoint,PrimeRemainderFractionalHarmonicLog.fractionalLog,
      PrimeRemainderDyadicCutoffBound.meshFactor]

theorem weight_eq (g : Grid) (x y i p C E K κ f : PTm n) (h : Γ ⊢[PRAAx] same g x y) :
    Γ ⊢[PRAAx] weight g i x p C E K κ f ≐ weight g i y p C E K κ f := by
  unfold weight
  rw [prefix_body_at,prefix_body_at]
  refine qsub_congr (qmul_congr (GaussianDominantPairAlgebra.radius_congr (.eqRefl _) (denominator g x y h))
    (qadd_congr (qadd_congr (qmul_congr (.eqRefl _) ?_) (qmul_congr (.eqRefl _) (log g x y i h)))
      (.eqRefl _))) (share g x y i h)
  ipra_congr (PrimeRemainderPositiveLaplaceExponentialRepresentative.sample
    (var 0) (var 1) (var 2) (var 3) (var 4) : PTm 5) with
    [.eqRefl p,node g x y i h,denominator g x y h,.eqRefl (monus E C),.eqRefl E]
    using [RHContourMellinWindow.subst_sample]

#print axioms numerator_eq
#print axioms log
#print axioms weight_eq

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.RHContourQueryRows
