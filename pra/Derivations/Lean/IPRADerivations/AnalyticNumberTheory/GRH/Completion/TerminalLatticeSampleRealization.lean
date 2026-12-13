import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitChecks
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalContextPackets

/-! Remaining data at a single maximal extension of the cofinal guard. A realization gives the scalar inequality there, without a uniform selection of samples. -/

set_option autoImplicit false
set_option maxHeartbeats 1520000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open GaussianRationalRowElimination (shape)
open SpreadColumnBasis (ambient classes_project rank_of_coisometry search_of_entry boundary)
open SpreadTranslateStack (stack width)
open SpreadInducedAction (coisometry)
open TerminalSourceFamilyTable (familyAt tableSize)
open GaussianRationalConjugation (point)
open GaussianRationalMetric (distanceBounded)
open TerminalContext (Uses Consistent close)
open TerminalOriginalPrimeExponent (SourceData)
open SpreadGramEntries (Coordinates)
open PrimeRemainderCenterName (source)
open PrimeRemainderCofinalPlaces (cutoffWithPlaces)
open ScalarElevenCofinal (scalarAtCutoff11)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianTranslatedNonconstant (recode)
open SpreadMatrixCompression (rowGram)
open TerminalContext (shape_of_rows identity_of_entries)

variable {Γ : List (Fm PTm 1)}

/-- Tests shared by the direct and precomputed choices of sample. -/
structure Readings (s : Inputs) (t : PTm 1) (Ω : Set (Fm PTm 1))
    (p : OrbitSample s t) (o : SourceData) (h k : PTm 1) where
  X : Coordinates
  B : PTm 2
  perm : PTm 2
  inv : PTm 2
  H : PTm 1
  W : PTm 1
  height : PTm 1
  gp : PTm 1
  gm : PTm 1
  j : PTm 1
  j' : PTm 1
  F : PTm 1
  τ : PTm 1
  g : PTm 2
  w : PTm 2
  D : PTm 1
  extra : PTm 1
  hM : le one p.M ∈ Ω
  orbit : SpreadStackOrbit.checks s cutoffCoordinate t p.M X p.T B perm inv p.j₀ p.a.columns
    p.c p.z p.f H W p.request ∈ Ω
  cellIndex : lt p.l (tableSize p.S) ∈ Ω
  occupied : le one (length (familyAt p.S p.q p.l)) ∈ Ω
  support : le one p.a.support ∈ Ω
  positive : p.rates.positive ∈ Ω
  hF : le one F ∈ Ω
  hD : le one D ∈ Ω
  group : le one p.a.group ∈ Ω
  rows : (length p.Q ≐ p.a.columns) ∈ Ω
  cols : ∀ i : PTm 1, lt i p.a.columns ∈ Ω → (length (entry p.Q i) ≐ p.R) ∈ Ω
  orth : ∀ i j : PTm 1, lt i p.a.columns ∈ Ω → lt j p.a.columns ∈ Ω →
    (recode (cell (rowGram p.Q p.a.columns p.R) i j) ≐ delta i j) ∈ Ω
  field : fieldInput p.data p.L p.r ∈ Ω
  live : liveEntries p.data p.L p.r j j' ∈ Ω
  primary : primaryChecks p.data p.L p.r p.rates p.margins p.S p.q p.l p.u ∈ Ω
  label : lt p.i p.a.degree ∈ Ω
  probes : localCheck p.data p.L p.r o F τ h k g w p.u ∈ Ω
  payment : rateReading p.data p.L p.r p.rates o F τ h k g w D extra
    (allowance s cutoffCoordinate t p.M p.r p.a.columns p.m height gp gm) ∈ Ω

structure Realization (s : Inputs) (t : PTm 1) (Ω : Set (Fm PTm 1)) where
  p : OrbitSample s t
  o : SourceData
  h : PTm 1
  k : PTm 1
  tests : Readings s t Ω p o h k
  charge : charges o h k ∈ Ω
  cap : le (heightAt p.data p.L p.r (referenceAt p.data p.L p.r p.u p.i)) p.V ∈ Ω
  paired : p.partners Ω

namespace Realization

variable {s : Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}

private theorem keep {a : Fm PTm 1} (ha : a ∈ Ω) (h : Uses Ω Γ) : Uses Ω (a :: Γ) := by
  simpa only [Uses,List.forall_mem_cons] using And.intro ha h

private theorem get (_ : Uses Ω Γ) (i : Fin Γ.length) : Γ ⊢[PRAAx] Γ.get i :=
  .hyp (List.get_mem _ _)

theorem local_estimate (w : Realization s t Ω) (max : Maximal Consistent Ω)
    (srcF : source s.leftModulus s.twist ∈ Ω) (srcG : source s.rightModulus s.twist ∈ Ω)
    (large : le (cutoffWithPlaces s t) cutoffCoordinate ∈ Ω) :
    ∃ m : PTm 1, le one m ∈ Ω ∧ scalarAtCutoff11 s t m ∈ Ω := by
  let p := w.p
  let r := w.tests
  have empty : Uses Ω [] := by simp [Uses]
  have sq := shape_of_rows max _ _ _ r.rows r.cols
  have iso := identity_of_entries max _ _ r.orth
  have hv : le one p.a.columns ∈ Ω := close max (keep r.orbit empty) Prf.hyp0.andE₁
  have use := keep r.cellIndex <| keep r.occupied <| keep hv <| keep r.group <| keep sq <|
    keep iso <| keep r.primary empty
  have read := get use
  have caps := close max use (p.caps_ready (read 0) (read 1) (read 2) (read 3) (read 4) (read 5) (read 6))
  have raw := p.raw_ready max r.cellIndex r.occupied hv r.group r.label sq iso r.field w.paired
  have layout := packed_layout (Γ := []) p.j₀ p.d p.a.columns p.R p.m p.Q p.key p.payload
  exact local_of_packets max s t p.M r.X p.P p.second frontReader backReader frontReader p.inner
    r.B r.perm r.inv p.j₀ p.c p.z p.f r.H r.W p.request r.height r.gp r.gm p.a p.L₀ p.rates p.b
    p.S p.q p.l p.Q one p.V p.u p.i r.j r.j' w.o r.F r.τ w.h w.k r.g r.w r.D r.extra
    srcF srcG large r.hM r.orbit r.cellIndex r.occupied r.support r.positive r.hF r.hD w.charge r.group
    r.rows r.cols r.orth (close max empty layout) (close max empty (front_at p.j₀ p.d p.R p.m p.key p.payload))
    r.field r.live caps (close max empty p.grid_ready) r.label w.cap raw r.probes r.payment

end Realization

#print axioms Realization.local_estimate

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
