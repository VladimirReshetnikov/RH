import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPolynomialPacket
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexResponseBudget

/-! # One initial-block estimate for both sides of the orbit

The two polynomial tables use the same scale, degree, root list,
column budget and auxiliary length threshold. The signed comparison
is independent of the sample precision. -/

set_option autoImplicit false
set_option maxHeartbeats 840000
set_option maxRecDepth 18000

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
open TerminalLatticeSample (polynomialPacket packet_of_polynomial unitArch withUnitEntry)
open TerminalRateAccount (margins)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D u : PTm 1)

def polynomialSides (K : PTm 1) (v h : ZT 1) :=
  let a := w.profile
  let r := w.selectedRank S t D
  let L := withUnitEntry a w.frame.cut (w.twistSegment S t D)
  let b := margins (unitArch (ZT.ofNat zero) v) K a.columns w.fillingCap
  let test := fun P => polynomialPacket a.filling a.generator L P a.degree u a.classes a.rows
    a.coordinates a.columns a.group a.support r (ceiling K h) b.short
  test a.conjugate ⋏ test a.original

theorem initial_of_polynomial {x K A B : PTm 1} {a g c v r : ZT 1}
    (hd : Γ ⊢[PRAAx] le one K)
    (orbit : Γ ⊢[PRAAx] w.orbitData S t D)
    (rank : Γ ⊢[PRAAx] le one (w.selectedRank S t D) ⋏ le (w.selectedRank S t D) w.profile.columns)
    (cap : Γ ⊢[PRAAx] rationalLE (w.poolBox S t D) (multiply x x))
    (bound : Γ ⊢[PRAAx] bounded (embed x) A B)
    (ge : Γ ⊢[PRAAx] le B A) (rate : Γ ⊢[PRAAx] under A B K a)
    (size : Γ ⊢[PRAAx] under w.projectionSize one K g)
    (fit : Γ ⊢[PRAAx] zle (ZT.ofNat (w.selectedRank S t D) *
      (g + (a+a) + r + ZT.ofNat one) + ZT.ofNat one) c)
    (h : Γ ⊢[PRAAx] w.polynomialSides S t D u K v r) :
    Γ ⊢[PRAAx] w.initialSides S t D u K c v := by
  have e := w.response_lower S t D hd orbit rank cap bound ge rate size fit
  exact .andI (packet_of_polynomial h.andE₁ e) (packet_of_polynomial h.andE₂ e)

#print axioms initial_of_polynomial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
