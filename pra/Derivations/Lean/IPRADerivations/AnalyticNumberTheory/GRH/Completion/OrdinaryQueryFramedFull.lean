import IPRADerivations.Analysis.Polynomials.Products.RationalPolynomialSystemRecovery
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.OrdinaryQueryFramedLift
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.SpreadIndexPairedCorrections

/-! # Nonvanishing of the corrected determinant for the translated columns

The polynomial system only uses the original table. One certified
conjugate image of the generator fixes the reflected table, and a
rational decoder can certify the rank of the completed columns. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 48000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded

open_ipra
open LeanProofs.IPRA.Analysis
open GaussianWitness (forGrid)
open OrdinaryInvolutionQueryRule (Request)
open OrdinaryInvolutionQueryRule.Request (movingOrder)
open RationalPaddedBasis (completed)
open RationalPolynomialSystem (recovers regular_of_padded_recovery)
open RationalPrimeValuation (nonzero nonzero_power)
open RationalScalarPowerGaussianEmbedding renaming power → scalarPower
open SpreadRamifiedIndex (OrbitWitness)
open TerminalLatticeSample (admissible coefficientRank fieldInput fixed gammaIndex liveEntries volumeIndex)
open TerminalLatticeSample.Pairing (certified)

variable {Γ : List (Fm PTm 1)} (q : Request) (m P e L : PTm 1) (a : TerminalTraceGram.Data 1) (C : PTm 1)

def conjugateOrbit : OrbitWitness :=
  let s := q.movingInputs
  (framedOrbit q m P e L a).pairedCorrections s (movingOrder q.tailOrder) (fieldDiscriminant s) C

theorem conjugate_frame :
    let g := conjugateOrbit q m P e L a C
    g = framedOrbit q m P e g.frame.cut g.frame.trace := rfl

theorem framed_full (J : LiftRows) (i : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder)
    (hi : Γ ⊢[PRAAx] lt i (succ e))
    (conj : Γ ⊢[PRAAx] certified a.generator C (succ e) i) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let I := fieldDiscriminant s
    let g := conjugateOrbit q m P e L a C
    let r := g.selectedRank s t I
    let d := (g.withBasis s t I).frame
    let f := (orbitLiftInput q g J).field
    (Γ ⊢[PRAAx] fieldInput d.trace d.cut r) →
    (Γ ⊢[PRAAx] coefficientRank d.trace d.cut r) →
    (Γ ⊢[PRAAx] liveEntries d.trace d.cut r (gammaIndex d.trace d.cut) (volumeIndex d.trace d.cut)) →
    (Γ ⊢[PRAAx] admissible d.trace ⋏ f.full r ⋏ nonzero (f.q r) ⋏ nonzero (scalarPower (f.q r) (succ P))) := by
  intro s t I g r d f field test live
  let w := framedOrbit q m P e L a
  have src := (Prf.impI ((forGrid m).coset_orbit_data q hN)).ofNil.impE guard
  have orbit : Γ ⊢[PRAAx] w.orbitData s t I :=
    .andI (.andI src.andE₁.andE₁ (.andI (Common.one_le_succ P) src.andE₁.andE₂.andE₂)) src.andE₂
  have ranks := (Prf.impI (framed_lift_ranks q m P e L a hN)).ofNil.impE guard
  have hr := ranks.andE₁.andE₂.andE₂
  have h := w.full_of_corrected_pair s t I C i orbit hi conj
    (.andI hr.andE₁ hr.andE₂.andE₁) field test live
  have nz := f.unit _ _ (f.inverse_of_rank r field.andE₁ h.andE₂)
  exact .andI h.andE₁ (.andI h.andE₂ (.andI nz (nonzero_power _ nz)))

theorem framed_rank_of_recovery (W : PTm 1)
    (hN : ([] : List (Fm PTm 1)) ⊢[PRAAx] le (num 100) q.N)
    (guard : Γ ⊢[PRAAx] q.supplyGuard q.tailOrder) :
    let s := q.movingInputs
    let t := movingOrder q.tailOrder
    let I := fieldDiscriminant s
    let w := translatedOrbit q m
    let r := w.selectedRank s t I
    let v := w.frame.trace.columns
    let X := w.maps.target
    let U := w.selectedBasis s t I
    let d := ((conjugateOrbit q m P e L a C).withBasis s t I).frame
    let f := fixed d.trace d.cut r
    (Γ ⊢[PRAAx] recovers a.generator (succ e) f.right f.entryDegree f.rowCount v W
      (completed U X r v) (X+v)) →
    (Γ ⊢[PRAAx] coefficientRank d.trace d.cut r) := by
  intro s t I w r v X U d f read
  have h := (Prf.impI (framed_lift_ranks q m P e L a hN)).ofNil.impE guard
  exact regular_of_padded_recovery h.andE₁.andE₂.andE₂.andE₂.andE₁ h.andE₂ read

#print axioms conjugate_frame
#print axioms framed_full
#print axioms framed_rank_of_recovery

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.OrdinaryInvolutionBounded
