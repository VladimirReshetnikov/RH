import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerIntervalFloor
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryPrimePowerHeight
import IPRADerivations.AnalyticNumberTheory.GRH.Primes.Progressions.OrdinaryGaussianPeakSplit

/-! Quantitative cluster variation and relative phase-drift floors around the chosen peak:
at cluster precision `m ≥ 32 n U² q³` the Lipschitz variation of the interval transform is at
most `1/(8 ηDen) = η/8`, at `C m ≥ 8 L (2C + H + 3)` the total phase drift over log-length `L`
is at most `1/8`, and combining both with `3/4` real-part peak dominance yields `|Re| ≥ η/2`. -/

set_option autoImplicit false
set_option maxHeartbeats 400000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands

open_ipra exports
open LeanProofs.IPRA.Probability.Variance (ad)
open OrdinaryGaussianRates (closePair phaseClose phaseSide)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def clusterPrecision (q H : PTm n) := num 8*intervalEtaDen q H*(q*q*q)
def phaseDriftThreshold (C H L : PTm n) := num 8*L*(two*C+H+num 3)

private theorem mul_ad_le (m a b B : PTm n)
    (h1 : Γ ⊢[PRAAx] le (m*a) (m*b+B)) (h2 : Γ ⊢[PRAAx] le (m*b) (m*a+B)) :
    Γ ⊢[PRAAx] le (m*ad a b) B := by
  ipra_cases (le_total a b) as [hle,hge] with [h1,h2]
  · have heq := eq_add_of_le hle
    ipra_le sl h2 with 𝔞 m * natEq hle - 𝔞 m * natEq heq
  · have heq := eq_add_of_le hge
    ipra_le sl h1 with 𝔞 m * natEq hge - 𝔞 m * natEq heq

theorem close_pair_l1 (D m x y u v : PTm n)
    (h : Γ ⊢[PRAAx] closePair D m x u ⋏ closePair D m y v) :
    Γ ⊢[PRAAx] le (m*(ad x u+ad y v)) (two*D) := by
  have hx := mul_ad_le m x u D h.andE₁.andE₁ h.andE₁.andE₂
  have hy := mul_ad_le m y v D h.andE₂.andE₁ h.andE₂.andE₂
  ipra_le sl hx + sl hy

theorem lipschitz_eighth (q H D m x y u v D₀ N₀ Nd Dd : PTm n)
    (hD : Γ ⊢[PRAAx] le one D) (_hD₀ : Γ ⊢[PRAAx] le one D₀) (hm : Γ ⊢[PRAAx] le one m)
    (hη : Γ ⊢[PRAAx] le D₀ (intervalEtaDen q H*N₀))
    (hclose : Γ ⊢[PRAAx] closePair D m x u ⋏ closePair D m y v)
    (hprec : Γ ⊢[PRAAx] le (clusterPrecision q H) m)
    (hclip : Γ ⊢[PRAAx] le (two*D*Nd) (q*q*q*(ad x u+ad y v)*Dd)) :
    Γ ⊢[PRAAx] le (num 8*Nd*intervalEtaDen q H) Dd ⋏ le (num 8*Nd*D₀) (N₀*Dd) := by
  have h1 := close_pair_l1 D m x y u v hclose
  have g1 : Γ ⊢[PRAAx] le (num 8*Nd*intervalEtaDen q H) Dd := by
    apply Common.mul_cancel_le (Common.one_le_mul _ _ hm (Common.one_le_mul _ _ Common.one_le_two hD))
    unfold clusterPrecision at hprec
    ipra_le 8 * 𝔞 (intervalEtaDen q H) * 𝔞 m * sl hclip +
      8 * 𝔞 (intervalEtaDen q H) * 𝔞 (q*q*q) * 𝔞 Dd * sl h1 +
      2 * 𝔞 D * 𝔞 Dd * sl hprec
  refine .andI g1 ?_
  ipra_le 8 * 𝔞 Nd * sl hη + 𝔞 N₀ * sl g1

theorem phase_drift_eighth (C D H V W m x y u v L : PTm n)
    (_hC : Γ ⊢[PRAAx] le one C) (hm : Γ ⊢[PRAAx] le one m)
    (h : Γ ⊢[PRAAx] phaseClose C D H V W m x y u v)
    (hthr : Γ ⊢[PRAAx] le (phaseDriftThreshold C H L) (C*m)) :
    Γ ⊢[PRAAx] le (num 8*L*ad (phaseSide C D V W x y v) (phaseSide C D V W u v y)) (C*D*D*V) := by
  have had := mul_ad_le m (phaseSide C D V W x y v) (phaseSide C D V W u v y)
    ((two*C+H+num 3)*D*D*V) h.andE₁ h.andE₂
  apply Common.mul_cancel_le hm
  unfold phaseDriftThreshold at hthr
  ipra_le 8 * 𝔞 L * sl had + 𝔞 D * 𝔞 D * 𝔞 V * sl hthr

theorem cluster_real_part_floor (ηDen D₀ N₀ Nd Dd Np Dp Rstar Ri Dr : PTm n)
    (hD₀ : Γ ⊢[PRAAx] le one D₀) (hDd : Γ ⊢[PRAAx] le one Dd)
    (hDp : Γ ⊢[PRAAx] le one Dp) (_hDr : Γ ⊢[PRAAx] le one Dr)
    (hη : Γ ⊢[PRAAx] le D₀ (ηDen*N₀))
    (hnd : Γ ⊢[PRAAx] le (num 8*Nd*D₀) (N₀*Dd))
    (hnp : Γ ⊢[PRAAx] le (num 8*Np) Dp)
    (hstar : Γ ⊢[PRAAx] le (num 3*N₀*Dr) (num 4*D₀*Rstar))
    (hdiff : Γ ⊢[PRAAx] le (Rstar*Dd*Dp*D₀) (Ri*Dd*Dp*D₀+Nd*Dp*D₀*Dr+Np*N₀*Dd*Dr)) :
    Γ ⊢[PRAAx] le (N₀*Dr) (two*D₀*Ri) ⋏ le Dr (two*ηDen*Ri) := by
  have hN₀ : Γ ⊢[PRAAx] le one N₀ := by
    ipra_cases (lt_or_le zero N₀) as [pos,z] with [hD₀,hη]
    · exact pos
    · refine .botE _ (not_succ_le_self zero _ ?_)
      ipra_le sl hD₀ + sl hη + 𝔞 ηDen * sl z
  have g1 : Γ ⊢[PRAAx] le (N₀*Dr) (two*D₀*Ri) := by
    apply Common.mul_cancel_le (Common.one_le_mul _ _ (show Γ ⊢[PRAAx] le one (num 4) by ipra_le!)
      (Common.one_le_mul _ _ hDd (Common.one_le_mul _ _ hDp hD₀)))
    ipra_le 2 * 𝔞 Dd * 𝔞 Dp * 𝔞 D₀ * sl hstar +
      8 * 𝔞 D₀ * sl hdiff +
      𝔞 Dp * 𝔞 D₀ * 𝔞 Dr * sl hnd +
      𝔞 N₀ * 𝔞 Dd * 𝔞 D₀ * 𝔞 Dr * sl hnp
  refine .andI g1 ?_
  apply Common.mul_cancel_le hN₀
  ipra_le sl g1 + 2 * 𝔞 Ri * sl hη

#print axioms close_pair_l1
#print axioms lipschitz_eighth
#print axioms phase_drift_eighth
#print axioms cluster_real_part_floor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryPrimeBands
