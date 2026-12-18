import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmBoxRate
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPolynomialSides

/-! # Compute the original-scale ceiling for both polynomial tables

The block, dual metric and selected rank determine the log budget
before any polynomial is evaluated at a sample. -/

set_option autoImplicit false
set_option maxHeartbeats 1270000
set_option maxRecDepth 24000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalLogarithmRate (boxRate box_fits box_prices)
open TerminalSourceProjectedCoordinates (projectionFactor)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D u K : PTm 1) (c v : ZT 1)

def responseRate :=
  boxRate (w.poolBox S t D) w.projectionSize K (w.selectedRank S t D) c

theorem initial_of_computed (hd : Γ ⊢[PRAAx] le one K)
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D)
    (rank : Γ ⊢[PRAAx] le one (w.selectedRank S t D) ⋏ le (w.selectedRank S t D) w.profile.columns)
    (hc : Γ ⊢[PRAAx] le one w.profile.classes) (hg : Γ ⊢[PRAAx] le one w.profile.group)
    (h : Γ ⊢[PRAAx] w.polynomialSides S t D u K c v (w.responseRate S t D K c)) :
    Γ ⊢[PRAAx] w.initialSides S t D u K c v := by
  let x := w.poolBox S t D
  have hm := w.support_positive S t D orbit rank.andE₁
  have hq : Γ ⊢[PRAAx] le one w.projectionSize := by
    ipra_pos [hc,hg,hm] using [projectionSize,projectionFactor]
  have p := RationalSquareCover.radius x hd
  have e := box_prices x hd hq
  exact w.initial_of_polynomial S t D u hd orbit rank (RationalSquareCover.cap x hd)
    p.andE₂.andE₂ p.andE₂.andE₁ e.andE₁.andE₁ e.andE₂.andE₁
    (box_fits x w.projectionSize K c rank.andE₁) h

#print axioms initial_of_computed

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
