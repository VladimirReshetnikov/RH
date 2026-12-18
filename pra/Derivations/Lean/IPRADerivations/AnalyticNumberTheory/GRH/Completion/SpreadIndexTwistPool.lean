import IPRADerivations.Analysis.LinearAlgebra.Matrices.RationalEntryHeight
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalColumnMassMaximum
import IPRADerivations.Analysis.Logarithm.PositiveAxis.Bounds.RationalLogarithmColumnBudget
import IPRADerivations.Analysis.LinearAlgebra.Gram.RationalDualPeak
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexUniformPool
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexTwistBasis

/-! # Price the selected basis by its maximum column mass

The product of the maximum squared pool length and the maximum
inverse diagonal bounds every squared coordinate after translation.
The common response uses the exact maximum mass of the selected
columns. The pool estimate bounds this maximum independently. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 20000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianPositiveRealArithmetic (sign)
open GaussianRationalSyntheticBounds (natCode)
open RationalLogarithmRate (allowance_spec)
open TerminalRateBudget (scale raw scale_positive)
open TerminalSourceProjectedCoordinates (projectionFactor)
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

def peakMass :=
  RationalColumnMass.maximum (w.selectedBasis S t D) w.maps.target (w.selectedRank S t D)

theorem peakMass_le {x : PTm 1} (orbit : Γ ⊢[PRAAx] w.orbitData S t D)
    (hr : Γ ⊢[PRAAx] le one (w.selectedRank S t D))
    (cap : Γ ⊢[PRAAx] rationalLE (w.poolBox S t D) (multiply x x)) :
    Γ ⊢[PRAAx] rationalLE (w.peakMass S t D) (radius w.maps.target x) :=
  RationalColumnMass.maximum_le hr (w.selected_mass S t D orbit cap)

variable (u K fill : PTm 1) (c v : ZT 1)

def response :=
  let a := w.profile
  let W := w.peakMass S t D
  let q := natCode (projectionFactor a.classes a.group)
  RationalLogarithmRate.allowance (multiply q (multiply W W)) (scale K a.columns) (w.selectedRank S t D) (raw a.columns c)

theorem response_spec (hd : Γ ⊢[PRAAx] le one K)
    (hr : Γ ⊢[PRAAx] le one (w.selectedRank S t D)) :
    let a := w.profile
    let R := w.response S t D K c
    let b := margins (unitArch c v) K a.columns fill
    Γ ⊢[PRAAx] sign R ⋏ TerminalRestrictedGram.price a.classes a.group (w.selectedRank S t D)
      (cost (w.peakMass S t D) R) b.selected := by
  intro a R b
  let W := w.peakMass S t D
  let q := natCode (projectionFactor a.classes a.group)
  have h := allowance_spec (multiply q (multiply W W)) (raw a.columns c)
    (scale_positive K a.columns hd) hr
  refine .andI h.andE₁ ?_
  unfold TerminalRestrictedGram.price RationalConvexSecants.scale cost
  ipra_rw [← RationalAlgebra.multiply_associative] using
    [RationalArgmin.subst_rationalLE,RationalScalarPowerGaussianEmbedding.subst_power]
  exact h.andE₂

def fillingCap :=
  let a := w.profile
  RationalEntryHeight.height a.filling a.rows a.coordinates

theorem filling_cap :
    Γ ⊢[PRAAx] TerminalGeneratorFilling.filling w.profile.filling w.profile.rows w.profile.coordinates
      w.fillingCap :=
  RationalEntryHeight.all_entries _ _ _

def initialSides :=
  let a := w.profile
  let r := w.selectedRank S t D
  let L := withUnitEntry a w.frame.cut (w.twistSegment S t D)
  let b := margins (unitArch c v) K a.columns w.fillingCap
  let A := TerminalLatticeSample.pool a.generator a.degree L u
  let R := w.response S t D K c
  let test := fun P => packetTests a.filling A P a.degree a.classes a.rows a.coordinates
    a.columns a.group a.support r R b.short
  test a.conjugate ⋏ test a.original

theorem sides_of_initial
    (hd : Γ ⊢[PRAAx] le one K) (hr : Γ ⊢[PRAAx] le one (w.selectedRank S t D))
    (h : Γ ⊢[PRAAx] w.initialSides S t D u K c v) :
    Γ ⊢[PRAAx] w.twistSides S t D u K w.fillingCap (w.response S t D K c) (w.peakMass S t D) c v := by
  ipra_rcases w.response_spec S t D K w.fillingCap c v hd hr as ⟨pos,price⟩
  exact .andI w.filling_cap (.andI pos (.andI
    (.orI₂ (.andI (RationalColumnMass.bounded_maximum _ _ _) price)) h))

#print axioms selected_mass
#print axioms peakMass_le
#print axioms response_spec
#print axioms filling_cap
#print axioms sides_of_initial

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.SpreadRamifiedIndex.OrbitWitness
