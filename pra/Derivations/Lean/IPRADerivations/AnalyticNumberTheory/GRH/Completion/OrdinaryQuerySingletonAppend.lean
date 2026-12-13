import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQuerySingletonConstruct
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitLiteralAppend

/-! Compute the complete Gram test on the final sample after an arbitrary extension of the literal library. At equal width this suffices for all ordinary packet bounds. -/

set_option autoImplicit false
set_option maxHeartbeats 1850000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalLatticeSample (OrbitSample frontReader front_at)
open TerminalLatticeSample.OrbitSample (zeroReader oneReader amplitudeReader residueRows)
open NearRowsCofinal (cutoffCoordinate)
open SpreadPacketAction (Levels)
open SpreadRamifiedBudget (accuracy)
open TerminalContext (Consistent Uses close)

variable {s : PrimeRemainderPairedSourceConfiguration.Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}

theorem appended_gram (p : OrbitSample s t) (L : Levels 1) (D R E : PTm 1)
    (max : Maximal Consistent Ω) (f : L.valid ∈ Ω)
    (hk : le one p.K ∈ Ω) (hg : le one p.a.group ∈ Ω) (hx : le one p.a.support ∈ Ω)
    (hi : lt p.i p.a.degree ∈ Ω) (hc : le one p.c ∈ Ω)
    (w : le p.d (p.K*L.classes) ∈ Ω) :
    let b := TerminalJoinNearBound.base s cutoffCoordinate t
    le (num 9) b ∈ Ω → gramTests ((p.extendedSeed (accuracy b) E).reflectedSample L D R) Ω := by
  intro b hb j l hj hl
  let Δ := [L.valid,le one p.K,le one p.a.group,le one p.a.support,lt p.i p.a.degree,
    le (num 9) b,le one p.c,le p.d (p.K*L.classes),lt j p.d,lt l p.d]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  have use : Uses Ω Δ := by
    change lt j p.d ∈ Ω at hj
    change lt l p.d ∈ Ω at hl
    simp [Δ,Uses,f,hk,hg,hx,hi,hb,hc,w,hj,hl]
  let B := accuracy b
  let u := (p.extendedSeed B E).reflectedSample L D R
  have pos : Δ ⊢[PRAAx] le one b := le_trans (by ipra_pos) (get 5)
  have ha : Δ ⊢[PRAAx] le one B :=
    Common.one_le_mul _ _ (Common.one_le_mul (num 8) b (by ipra_pos) pos) pos
  have hd := Common.one_le_mul p.c _ (get 6) (pw_one_le (Common.one_le_succ p.z) p.f)
  have act := ((p.extendedSeed B E).reflected L D R).residue_laws L (get 0)
  have key := front_at (Γ := Δ) u.j₀ u.d u.R u.m u.key u.payload
  exact close max use (SpreadPacketLiteral.scalar u.ambientPacket u.R p.d u.inner b j l pos hd
    (SpreadPacketLiteral.principal frontReader zeroReader oneReader amplitudeReader residueRows
      u.W u.a.degree u.i p.K p.a.group p.a.support u.inner L.classes p.d B j l
      key (p.extended_reads L D R B E (get 4) ha) act.andE₁ (get 1) (get 2) (get 3)
      (get 7) (get 8) (get 9)))

theorem packet_append (p : OrbitSample s t) (L : Levels 1) (R E : PTm 1)
    (max : Maximal Consistent Ω) (f : L.valid ∈ Ω)
    (hk : le one p.K ∈ Ω) (hg : le one p.a.group ∈ Ω) (hx : le one p.a.support ∈ Ω)
    (hi : lt p.i p.a.degree ∈ Ω) (hc : le one p.c ∈ Ω)
    (w : (p.d ≐ p.K*L.classes) ∈ Ω) :
    let b := TerminalJoinNearBound.base s cutoffCoordinate t
    le (num 9) b ∈ Ω → le p.f b ∈ Ω → le (pw b (num 9)) (succ p.z) ∈ Ω →
    packetBounds (p.extendedSeed (accuracy b) E) L p.K R Ω := by
  intro b hb hf hl
  have use : Uses Ω [p.d ≐ p.K*L.classes] := by simp [Uses,w]
  have lo := close max use (le_congr Prf.hyp0 (.eqRefl _) (le_refl p.d))
  have up := close max use (le_congr (.eqRefl _) Prf.hyp0 (le_refl p.d))
  exact full_packet (p.extendedSeed (accuracy b) E) L R max f hk hc lo hb hf hl
    (appended_gram p L p.K R E max f hk hg hx hi hc up hb)

#print axioms appended_gram
#print axioms packet_append

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
