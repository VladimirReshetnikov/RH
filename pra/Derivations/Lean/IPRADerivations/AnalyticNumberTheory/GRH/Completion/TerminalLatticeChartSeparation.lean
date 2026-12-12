import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeChartTilt
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLocalIndex

/-! The coefficient tilt is injective on valuations and indices through m.
At the chosen shift it cancels the opposite tilt of the moment sequence. -/

set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.GapDecision (zabs)
open LeanProofs.IPRA.Signum (sg)
open Primes (prime)
open RationalPrimeValuation (nonzero value subst_nonzero subst_value)
open RationalSupMetric (numeratorOf)
open TerminalNewtonPrefix (subst_zle)

variable {n : ℕ} {Γ : List (Fm PTm n)}

open TerminalLocalIndex (discrete)

theorem strict_tilt (m j k : PTm n) (a b : ZT n)
    (hj : Γ ⊢[PRAAx] le j m) (hk : Γ ⊢[PRAAx] le k m) (hne : Γ ⊢[PRAAx] neg (k ≐ j))
    (h : Γ ⊢[PRAAx] zle (tilt m zero j a) (tilt m zero k b)) :
    Γ ⊢[PRAAx] zle (tilt m zero j a + ZT.ofNat one) (tilt m zero k b) := by
  unfold tilt at h ⊢
  ipra_cases (lt_or_le j k) as [lo,hi] with [hj,hk,hne,h]
  · have e := discrete (a+ZT.ofNat one) b m (by ipra_zle zsl h + sl lo)
    ipra_zle 𝔞 (succ m)*zsl e + sl hk + sl (zero_le j)
  · have gap : le k j :: Γ ⊢[PRAAx] lt k j := by
      ipra_cases (lt_or_le k j) as [v,w] with [hi,hne]
      · exact v
      · exact (hne.impE (le_antisymm hi w)).botE _
    have e := discrete a b m (by ipra_zle zsl h + sl hj + sl (zero_le k))
    ipra_zle 𝔞 (succ m)*zsl e + sl gap

theorem dominates (m j k t : PTm n) (a b x y : ZT n)
    (hj : Γ ⊢[PRAAx] le j m) (hk : Γ ⊢[PRAAx] le k m) (hne : Γ ⊢[PRAAx] neg (k ≐ j))
    (h : Γ ⊢[PRAAx] zle (tilt m zero j a) (tilt m zero k b))
    (u : Γ ⊢[PRAAx] zle (tilt m two (t+j) x) (tilt m two (t+k) y)) :
    Γ ⊢[PRAAx] zle (a+x+ZT.ofNat one) (b+y) := by
  have v := strict_tilt m j k a b hj hk hne h
  unfold tilt at u v
  apply discrete _ _ m
  ipra_zle zsl v + zsl u

theorem tilt_window (m d r i : PTm n) (x y : ZT n)
    (h : Γ ⊢[PRAAx] zle (tilt m two r x) (tilt m two i y))
    (lo : Γ ⊢[PRAAx] zle y (x+ZT.ofNat d)) :
    Γ ⊢[PRAAx] le r (i+succ m*d) := by
  unfold tilt at h
  have u : Γ ⊢[PRAAx] zle (ZT.ofNat r) (ZT.ofNat (i+succ m*d)) := by
    ipra_zle zsl h + 𝔞 (succ m)*zsl lo
  exact le_congr (add_zero _) (add_zero _) u

#print axioms strict_tilt
#print axioms dominates
#print axioms tilt_window

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeChart
