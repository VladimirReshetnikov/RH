import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitLiteral
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadPacketLiteralBound

/-! At any admissible source and embedding indices the programmed sample has zero Gram discrepancy. All dimensions come from the final reflected sample. -/

set_option autoImplicit false
set_option maxHeartbeats 650000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open SpreadPacketAction (Levels)
open SpreadRamifiedBudget (accuracy)
open SpreadPacketBudget (rawSquare)
open SpreadPacketProjection (small)
open SpreadPacketLiteral (principal scalar)
open TerminalContext (Consistent Uses close)

variable {Γ : List (Fm PTm 1)} {Ω : Set (Fm PTm 1)} {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

theorem literal_error (L : Levels 1) (D R b j l : PTm 1)
    (f : Γ ⊢[PRAAx] L.valid) (hk : Γ ⊢[PRAAx] le one p.K)
    (hg : Γ ⊢[PRAAx] le one p.a.group) (hx : Γ ⊢[PRAAx] le one p.a.support)
    (hi : Γ ⊢[PRAAx] lt p.i p.a.degree) (hb : Γ ⊢[PRAAx] le (num 9) b)
    (hc : Γ ⊢[PRAAx] le one p.c) (w : Γ ⊢[PRAAx] le p.d (p.K*L.classes))
    (hj : Γ ⊢[PRAAx] lt j p.d) (hl : Γ ⊢[PRAAx] lt l p.d) :
    let B := accuracy b
    let u := (p.literalSeed B).reflectedSample L D R
    Γ ⊢[PRAAx] small (rawSquare b p.d)
      (SpreadPacketBudget.error u.ambientPacket u.R p.d u.inner (B*B) j l) := by
  intro B u
  have pos : Γ ⊢[PRAAx] le one b := le_trans (by ipra_pos) hb
  have ha : Γ ⊢[PRAAx] le one B :=
    Common.one_le_mul _ _ (Common.one_le_mul (num 8) b (by ipra_pos) pos) pos
  have hd := Common.one_le_mul _ _ hc (pw_one_le (Common.one_le_succ p.z) p.f)
  have act := ((p.literalSeed B).reflected L D R).residue_laws L f
  have key := front_at (Γ := Γ) u.j₀ u.d u.R u.m u.key u.payload
  exact SpreadPacketLiteral.scalar u.ambientPacket u.R p.d u.inner b j l pos hd
    (SpreadPacketLiteral.principal frontReader zeroReader oneReader amplitudeReader residueRows
      u.W u.a.degree u.i p.K p.a.group p.a.support u.inner L.classes p.d B j l
      key (p.literal_reads L D R B hi ha) act.andE₁ hk hg hx w hj hl)

theorem literal_error_mem (L : Levels 1) (D R b j l : PTm 1) (max : Maximal Consistent Ω)
    (f : L.valid ∈ Ω) (hk : le one p.K ∈ Ω)
    (hg : le one p.a.group ∈ Ω) (hx : le one p.a.support ∈ Ω)
    (hi : lt p.i p.a.degree ∈ Ω) (hb : le (num 9) b ∈ Ω)
    (hc : le one p.c ∈ Ω) (w : le p.d (p.K*L.classes) ∈ Ω)
    (hj : lt j p.d ∈ Ω) (hl : lt l p.d ∈ Ω) :
    let B := accuracy b
    let u := (p.literalSeed B).reflectedSample L D R
    small (rawSquare b p.d)
      (SpreadPacketBudget.error u.ambientPacket u.R p.d u.inner (B*B) j l) ∈ Ω := by
  let Δ := [L.valid,le one p.K,le one p.a.group,le one p.a.support,lt p.i p.a.degree,
    le (num 9) b,le one p.c,le p.d (p.K*L.classes),lt j p.d,lt l p.d]
  have get (i : Fin Δ.length) : Δ ⊢[PRAAx] Δ.get i := .hyp (List.get_mem _ _)
  exact close max (Γ := Δ) (by simp [Δ,Uses,f,hk,hg,hx,hi,hb,hc,w,hj,hl])
    (p.literal_error L D R b j l (get 0) (get 1) (get 2) (get 3) (get 4)
      (get 5) (get 6) (get 7) (get 8) (get 9))

#print axioms literal_error
#print axioms literal_error_mem

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
