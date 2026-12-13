import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySingletonGram

/-! Use the exact discrepancy and the singleton action to pay the identity term of the link estimate. No independent bound on the fourth moment of the original packet is needed. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLatticeSample (OrbitSample)
open NearRowsCofinal (cutoffCoordinate)
open SpreadPacketAction (Levels sourceOperator)
open SpreadPacketBudget (stay)
open SpreadRamifiedBudget (accuracy)
open TerminalContext (Consistent Uses close)
open SpreadProjectedOrbit (identity_mem amplitudes principal packet)
open SpreadLinkYoung (deviation_test)
open SpreadPacketProjection (raw_moment moment_estimate)

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}

private theorem scale_mem (b : PTm 1) (max : Maximal Consistent Ω) (hb : le (num 9) b ∈ Ω) :
    le one (accuracy b*accuracy b) ∈ Ω := by
  refine close max (Γ := [le (num 9) b]) (by simp [Uses,hb]) ?_
  have a : [le (num 9) b] ⊢[PRAAx] le one b := le_trans (by ipra_pos) Prf.hyp0
  have h : [le (num 9) b] ⊢[PRAAx] le one (accuracy b) :=
    Common.one_le_mul _ _ (Common.one_le_mul (num 8) b (by ipra_pos) a) a
  exact Common.one_le_mul _ _ h h

theorem singleton_deviation (p : OrbitSample s t) (L : Levels 1) (D A : PTm 1)
    (max : Maximal Consistent Ω) (f : L.valid ∈ Ω)
    (hd : le one D ∈ Ω) (h : le D p.K ∈ Ω) (hc : le one p.c ∈ Ω)
    (e : raw (p.reflected L D A) L zero stay one zero Ω) :
    let u := p.reflectedSample L D A
    let b := TerminalJoinNearBound.base s cutoffCoordinate t
    le (num 9) b ∈ Ω → deviation_test u.ambientPacket u.R u.d u.inner b ∈ Ω := by
  intro u b hb
  let r := p.reflected L D A
  let E := r.discrepancy L zero stay one zero b
  have exp := close max (Γ := [le (num 9) b]) (by simp [Uses,hb])
    (r.discrepancy_formula L zero stay one zero b Prf.hyp0)
  have err := raw_moment (amplitudes u.ambientPacket zero) (principal (sourceOperator stay))
    one zero p.d b _ (packet u.R p.d u.inner) (pairT p.d (r.sourceKey L)) max (scale_mem b max hb) e
  have cap := r.expansion_mem L zero stay E one zero b max exp (moment_estimate E one zero p.d b max err)
  exact identity_mem u.ambientPacket zero (sourceOperator stay) u.R one zero u.d u.inner b
    (r.sourceKey L) max (width_mem p max hc)
    (close max (Γ := []) (by simp [Uses]) (le_refl one)) hb
    (fun g _ => p.singleton_covariance L D A g max f hd h) cap

#print axioms singleton_deviation

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
