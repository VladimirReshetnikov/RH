import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnMassRefinement
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistPool

/-! # A lower bound for the response allowance at the original scale

Use just the initial block and the dual metric. The scheduled
refinement is large enough to absorb the rounding of the multiplier
and the refined ceiling in one unit of the total signed budget. -/

set_option autoImplicit false
set_option maxHeartbeats 780000
set_option maxRecDepth 17000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianColumnTransfer (ceiling)
open GaussianRationalMetric (bounded)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalGaussianEmbedding (embed)
open RationalLogarithmRate (under)
open TerminalRateBudget (refinement scale_positive)
open TerminalSourceProjectedCoordinates (projectionFactor)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

def projectionSize :=
  let m := w.maps.target
  projectionFactor w.profile.classes w.profile.group * (m*m)

theorem response_lower {x K A B : PTm 1} {a g c r : ZT 1}
    (hd : Γ ⊢[PRAAx] le one K)
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D)
    (rank : Γ ⊢[PRAAx] le one (w.selectedRank S t D) ⋏ le (w.selectedRank S t D) w.profile.columns)
    (cap : Γ ⊢[PRAAx] rationalLE (w.poolBox S t D) (multiply x x))
    (bound : Γ ⊢[PRAAx] bounded (embed x) A B)
    (ge : Γ ⊢[PRAAx] le B A) (rate : Γ ⊢[PRAAx] under A B K a)
    (size : Γ ⊢[PRAAx] under w.projectionSize one K g)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat (w.selectedRank S t D) *
      (g + (a+a) + r + ZT.ofNat one) + ZT.ofNat one) c) :
    Γ ⊢[PRAAx] rationalLE (ceiling K r) (w.response S t D K c) := by
  have width : Γ ⊢[PRAAx] le (w.selectedRank S t D * succ two) (refinement w.profile.columns) := by
    unfold refinement
    ipra_le! with [rank.andE₂]
  exact RationalColumnMass.allowance_lower hd rank.andE₁ (scale_positive _ _ hd) width
    (w.peakMass_le S t D orbit rank.andE₁ cap) bound ge rate size fit

#print axioms response_lower

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
