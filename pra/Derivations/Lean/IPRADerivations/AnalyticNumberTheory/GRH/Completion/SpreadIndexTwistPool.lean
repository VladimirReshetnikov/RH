import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualPeak
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformPool
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistBasis

/-! # Pay for the selected basis from the original pool

The product of the maximum squared pool length and the maximum
inverse diagonal bounds every squared coordinate after translation.
One scalar bound pays for all selected columns of both packets. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (sign)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open RationalArgmin (rationalLE)
open RationalArithmetic (multiply)
open RationalColumnMass (bounded radius boxCost box_of_cost cost)
open RationalIndependentColumns (isometries)
open TerminalLatticeSample (unitArch withUnitEntry packetTests)
open TerminalRateAccount (margins)

variable {Γ : List (Fm PTm 1)} (w : OrbitWitness) (S : Inputs) (t D : PTm 1)

def poolBox :=
  let b := w.maps
  boxCost b.G (w.inputPool S t D) b.target b.width

theorem selected_mass {x : PTm 1} (h : Γ ⊢[PRAAx] w.orbitData S t D)
    (cap : Γ ⊢[PRAAx] rationalLE (w.poolBox S t D) (multiply x x)) :
    Γ ⊢[PRAAx] bounded (w.selectedBasis S t D) w.maps.target (w.selectedRank S t D)
      (radius w.maps.target x) := by
  let b := w.maps
  have p := h.andE₁.andE₂.andE₂
  have actions : Γ ⊢[PRAAx] isometries b.translations b.G b.order b.target b.actionCode :=
    h.andE₂.andE₂.andE₁.andE₂.andE₂.andE₂.andE₂.andE₁
  exact RationalColumnMass.orbit (w.scheduledSteps S t D) p.andE₁ p.andE₂.andE₁ p.andE₂.andE₂.andE₁
    actions (box_of_cost p.andE₁ p.andE₂.andE₁ cap)

variable (u K fill R x : PTm 1) (c v : ZT 1)

def initialSides :=
  let a := w.profile
  let r := w.selectedRank S t D
  let L := withUnitEntry a w.frame.cut (w.twistSegment S t D)
  let b := margins (unitArch c v) K a.columns fill
  let A := TerminalLatticeSample.pool a.generator a.degree L u
  let test := fun P => packetTests a.filling A P a.degree a.classes a.rows a.coordinates
    a.columns a.group a.support r R b.short
  TerminalGeneratorFilling.filling a.filling a.rows a.coordinates fill ⋏ sign R ⋏
    rationalLE (w.poolBox S t D) (multiply x x) ⋏
    TerminalRestrictedGram.price a.classes a.group r (cost (radius a.support x) R) b.selected ⋏
    test a.conjugate ⋏ test a.original

theorem sides_of_initial (orbit : Γ ⊢[PRAAx] w.orbitData S t D)
    (h : Γ ⊢[PRAAx] w.initialSides S t D u K fill R x c v) :
    Γ ⊢[PRAAx] w.twistSides S t D u K fill R (radius w.maps.target x) c v := by
  unfold initialSides at h
  ipra_rcases h as ⟨f,pos,cap,price,packets⟩
  exact .andI f (.andI pos (.andI (.orI₂ (.andI (w.selected_mass S t D orbit cap) price)) packets))

#print axioms selected_mass
#print axioms sides_of_initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
