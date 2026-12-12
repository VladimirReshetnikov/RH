import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryInvolutionRealEndpoint
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.RHContourTailCentre

/-! Apply the sign estimate to the actual source of the ordinary RH
disk test. The auxiliary exponent and barrier clock are fixed before
the integer estimate, independently of the two centre numerators. -/

set_option autoImplicit false
set_option maxHeartbeats 550000
set_option maxRecDepth 3600

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianCoefficientNameBounds (unit unit_positive)
open GaussianExponentialReference (unit_monotone)
open OrdinaryInvolutionLogEulerRows (modulus)
open OrdinaryInvolutionQueryRule (Request)
open PrimeRemainderMellinDirichletPrefix (panels)
open PrincipalTaylorPrescribedAgreement (report_length_paid)
open RHContourInitialShares (tail)
open RHContourRealClocks (largest)
open RHContourTailGrid (fixed_source at_base)
open RHContourTailMargin (tailCoefficient)
open RHContourTailParameters (precision)
open RHContourTailRows (near)
open RationalGaussianEmbedding (axis)
open SignedGammaWindowSelection.Grid (scalarAt)

variable {Γ : List (Fm PTm 1)}

namespace OrdinaryInvolutionQueryRule.Request

variable (r : Request) (L : PTm 1)

def observation := RHContourTailCentre.observation (r.longGrid L) r.κ r.plan.chart.T L

private theorem room (h : Γ ⊢[PRAAx] le (num 3) L) :
    Γ ⊢[PRAAx] le (precision L) (two*(two*unit L)) := by
  unfold precision unit
  ipra_le! with [h,RationalClosure.succ_le_two_pow L]

theorem long_room (h : Γ ⊢[PRAAx] le (num 3) L) :
    Γ ⊢[PRAAx] le (unit (precision L)) (RHContourTailCentre.height (r.longGrid L)) := by
  have mesh := (fixed_source (Γ := Γ) modulus r.d r.b (succ r.m) r.clock
    (by ipra_pos using [modulus])).andE₂.andE₂.andE₂
  have hM : Γ ⊢[PRAAx] le one (scalarAt r.grid.source.mesh x) :=
    le_congr (.eqRefl _) mesh.eqSymm (Common.one_le_mul (num 4) _ (by ipra_pos) (unit_positive _))
  exact le_trans (unit_monotone (room L h))
    (le_congr (one_mul _) (r.long_height L).eqSymm (mul_le_mul_right _ hM))

theorem positive_tail (M n : PTm 1) (hN : Γ ⊢[PRAAx] le (num 100) r.N)
    (hk : r.K = tailCoefficient) (hκ : Γ ⊢[PRAAx] axis r.κ)
    (hn : Γ ⊢[PRAAx] le n (panels (r.longGrid L) (unit L) x))
    (hp : Γ ⊢[PRAAx] le (precision L) r.p)
    (hL : Γ ⊢[PRAAx] le (num 3) L)
    (rows : Γ ⊢[PRAAx] near (r.observation L) M n x) :
    Γ ⊢[PRAAx] tail (r.longGrid L) M n x r.p r.w.C r.w.E r.K r.κ r.w.f := by
  have hT : Γ ⊢[PRAAx] le one r.plan.chart.T :=
    Common.one_le_mul _ _ (by ipra_pos) (le_trans (by ipra_pos) (report_length_paid r.N hN))
  have off : Γ ⊢[PRAAx] scalarAt zero x ≐ zero := by
    simp only [scalarAt,PTm.subst_zero]
    exact .eqRefl _
  let a := RHContourTailCentre.pair (r.longGrid L) r.κ
  have hc := RHContourTailCentre.close (r.longGrid L) r.κ r.plan.chart.T L hκ (r.long_room L hL)
  rw [hk]
  exact RHContourTailGrid.transfer (r.longGrid L) r.plan.chart.T L a.pos a.neg modulus M n r.p r.κ
    (fixed_source modulus r.d r.b (succ r.m) r.clock (by ipra_pos using [modulus]))
    off (at_base modulus) hT hn hp hκ hc rows

end OrdinaryInvolutionQueryRule.Request

namespace OrdinaryInvolutionRealChoice.Parameters

variable (s : Parameters) (N y : PTm 1)

private theorem three (a b : PTm 1) : Γ ⊢[PRAAx] le (num 3) (a+succ (two+b)) := by ipra_le!

theorem on_largest (M : PTm 1) (hN : Γ ⊢[PRAAx] le (num 100) N)
    (hk : s.K = tailCoefficient) (hκ : Γ ⊢[PRAAx] axis s.κ)
    (hp : Γ ⊢[PRAAx] le (precision (s.L N y)) (s.p N y)) :
    let r := s.request N y
    let h := r.realGrid s.W s.D s.c (s.P N y)
    let n := largest h s.c (r.duration s.W s.D) (s.P N y) (var 0)
    (Γ ⊢[PRAAx] near (r.observation (s.L N y)) M n Request.x) →
    (Γ ⊢[PRAAx] tail (s.source N y) M n Request.x r.p r.w.C r.w.E r.K r.κ r.w.f) := by
  intro r h n rows
  exact r.positive_tail (s.L N y) M n hN hk hκ (s.enough N y) hp (three _ _) rows

end OrdinaryInvolutionRealChoice.Parameters

#print axioms OrdinaryInvolutionQueryRule.Request.long_room
#print axioms OrdinaryInvolutionQueryRule.Request.positive_tail
#print axioms OrdinaryInvolutionRealChoice.Parameters.on_largest

end LeanProofs.IPRA.AnalyticNumberTheory.GRH
