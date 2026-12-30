import IPRADerivations.Analysis.RationalArithmetic.Representations.RationalCoverUnits
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryCeilings

/-! # The rational unit at full rank

Take the degree, rank, width and rational norm all equal to one.
The actual logarithm is zero. Full rank permits two loss units
above the computed maximum, so the net inequality can charge a
negative archimedean numerator before the maximum is taken. -/

set_option autoImplicit false
set_option maxHeartbeats 3900000
set_option maxRecDepth 47000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra


open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GeneratedModels (Generated theory)
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open GammaEulerMesh (factorial_positive)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RHEndpointUnit (cutoff)
open RationalGaussianEmbedding (scalarOne)
open RationalLogarithmRate (under_congr under_one under_weaken)
open RationalPositiveCover (scalar_one_parts)
open NearRowsCofinal (cutoffCoordinate)
open ScalarElevenCofinal (scalarAtCutoff11)
open RationalSupMetric (denominatorOf)
open TerminalDeterminantProduct (clearing principalNet principal_net_iff_maximum
  increased valuationClearing valuationRow)
open TerminalJoinNearBound (loss)
open TerminalRateClearing (exact_scale)

def unitPrincipalNet (q : Request) (B : PTm 1) :=
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder B
  principalNet s t B (fieldDiscriminant s) (valuationClearing z one) one one
    (valuationRow z scalarOne one one) (succ (denominatorOf scalarOne)) one
    (-ZT.ofNat (two*loss s cutoffCoordinate t B))

theorem scalar_of_unit_net {Γ : List (Fm PTm 1)} (q : Request) (B : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (pos : Γ ⊢[PRAAx] le one B) (net : Γ ⊢[PRAAx] unitPrincipalNet q B) :
    Γ ⊢[PRAAx] scalarAtCutoff11 q.movingInputs (movingOrder q.tailOrder) B := by
  let s := q.movingInputs
  let t := movingOrder q.tailOrder
  let z := principalData q q.tailOrder B
  let A := valuationClearing z one
  let R := valuationRow z scalarOne one one
  let V := maximumHeight q q.tailOrder B scalarOne one one one
  have src := (q.supply_sources q.tailOrder).impI.ofNil.impE guard
  have large := (q.supply_large q.tailOrder).impI.ofNil.impE guard
  have hd := (exact_scale s cutoffCoordinate t B src.andE₁ src.andE₂ large pos).andE₁
  have hz : Γ ⊢[PRAAx] le one z.baseLogDen := factorial_positive _
  have hA := Common.one_le_mul one _ (le_refl _) (Common.one_le_mul _ _ hz hz)
  have hP := Common.one_le_mul _ _ (factorial_positive z.far) hA
  have rep : Γ ⊢[PRAAx] le one (clearing z A*one*one) :=
    Common.one_le_mul _ _ (Common.one_le_mul _ _ hP (le_refl one)) (le_refl one)
  have room : Γ ⊢[PRAAx] zle (-ZT.ofNat (two*loss s cutoffCoordinate t B)) V :=
    (principal_net_iff_maximum s t B (fieldDiscriminant s) A one one R
      (succ (denominatorOf scalarOne)) one _ src large rep).andE₁.impE net
  apply scalar_of_full_rank_price q q.tailOrder B scalarOne one one hN guard pos
    (Common.one_le_mul _ _ (le_refl _) (le_refl _))
  refine under_weaken hd (under_congr hd scalar_one_parts.andE₁.eqSymm
    scalar_one_parts.andE₂.eqSymm (.eqRefl _) (ZT.eq_refl _) (under_one _ hd)) ?_
  change Γ ⊢[PRAAx] zle (ZT.ofNat zero) (ZT.ofNat one*increased s t B one V 2)
  ipra_zle [increased] zsl room

theorem rh_of_unit_principal_at_cutoff
    (h : let a := (ordinary cutoff).actual cutoff cutoff
         ∀ (M : PRAModel) (x : M.V), Generated M x → dominates M x →
           unitPrincipalNet a one ∈ theory M x) :
    RHDerivable := by
  apply rh_of_scalar_at_cutoff
  intro M x gen dom _
  let a := (ordinary cutoff).actual cutoff cutoff
  refine ⟨one,?_,?_⟩
  · change le one one ∈ theory M x
    ipra_derive []
    exact le_refl _
  · change scalarAtCutoff11 a.movingInputs (movingOrder a.tailOrder) one ∈ theory M x
    ipra_derive [guard := dom.ordinary_supply cutoff,net := h M x gen dom]
    exact scalar_of_unit_net a one (le_add_left _ _) guard (le_refl _) net

#print axioms scalar_of_unit_net
#print axioms rh_of_unit_principal_at_cutoff

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
