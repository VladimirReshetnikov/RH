import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountEnvelope
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalRateAccountCofinal
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCalibrated

/-! The remaining orbit and local tests after fixing prices in advance. A single signed comparison replaces the reading and its precision choice. -/

set_option autoImplicit false
set_option maxHeartbeats 950000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.ModelCompleteness (PRAModel)
open TerminalModelGuard (theory maximal)
open TerminalModelNumerals (Generated)
open TerminalLatticeSample (OrbitSample Readings localCheck fieldInput liveEntries)
open TerminalGainCofinalSource (data)
open TerminalRateClearing (denominator)
open TerminalRateSchedule (window)
open NearRowsCofinal (cutoffCoordinate)
open PrimeRemainderPairedSourceConfiguration (Inputs)
open LeanProofs.IPRA.Foundations.SequenceComposition (length)
open TerminalSourceFamilyTable (familyAt tableSize)
open TerminalContext (Uses close shape_of_rows identity_of_entries)
open SpreadGramEntries (Coordinates)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open GaussianPolynomialDeterminantTerms (cell)
open GaussianRationalFiberVandermonde (delta)
open GaussianTranslatedNonconstant (recode)
open SpreadMatrixCompression (rowGram)

variable {Γ : List (Fm PTm 1)}

structure Tests (s : Inputs) (t : PTm 1) (Ω : Set (Fm PTm 1))
    (p : OrbitSample s t) (prime h k : PTm 1) where
  X : Coordinates
  B : PTm 2
  perm : PTm 2
  inv : PTm 2
  H : PTm 1
  W : PTm 1
  j : PTm 1
  j' : PTm 1
  F : PTm 1
  τ : PTm 1
  g : PTm 2
  w : PTm 2
  hM : le one p.M ∈ Ω
  orbit : SpreadStackOrbit.checks s cutoffCoordinate t p.M X p.T B perm inv p.j₀ p.a.columns
    p.c p.z p.f H W p.request ∈ Ω
  cellIndex : lt p.l (tableSize p.S) ∈ Ω
  occupied : le one (length (familyAt p.S p.q p.l)) ∈ Ω
  support : le one p.a.support ∈ Ω
  hF : le one F ∈ Ω
  group : le one p.a.group ∈ Ω
  rows : (length p.Q ≐ p.a.columns) ∈ Ω
  cols : ∀ i : PTm 1, lt i p.a.columns ∈ Ω → (length (entry p.Q i) ≐ p.R) ∈ Ω
  orth : ∀ i j : PTm 1, lt i p.a.columns ∈ Ω → lt j p.a.columns ∈ Ω →
    (recode (cell (rowGram p.Q p.a.columns p.R) i j) ≐ delta i j) ∈ Ω
  field : fieldInput p.data p.L p.r ∈ Ω
  live : liveEntries p.data p.L p.r j j' ∈ Ω
  label : lt p.i p.a.degree ∈ Ω
  probes : localCheck p.data p.L p.r (data s cutoffCoordinate t p.M prime) F τ h k g w p.u ∈ Ω

variable {s : Inputs} {t : PTm 1} {Ω : Set (Fm PTm 1)}
variable {p : OrbitSample s t} {prime h k : PTm 1}

def unitCost (p : OrbitSample s t) := denominator s cutoffCoordinate t p.M

def budget (p : OrbitSample s t) :=
  envelope p.base p.L p.margins.filling (unitCost p) p.S p.q p.l

def Tests.affordable (u : Tests s t Ω p prime h k) (I : PTm 1) :=
  let o := data s cutoffCoordinate t p.M prime
  let z := chart p.data p.L p.r o u.F u.τ h k u.g u.w
  balance s cutoffCoordinate t p.M prime I p.r p.a.columns p.m z (budget p)

theorem prepend {a : Fm PTm 1} (ha : a ∈ Ω) (h : Uses Ω Γ) : Uses Ω (a :: Γ) := by
  simpa only [Uses,List.forall_mem_cons] using And.intro ha h

theorem item (_ : Uses Ω Γ) (i : Fin Γ.length) : Γ ⊢[PRAAx] Γ.get i :=
  .hyp (List.get_mem _ _)

theorem Tests.columns (u : Tests s t Ω p prime h k) (max : Maximal TerminalContext.Consistent Ω) :
    le one p.a.columns ∈ Ω :=
  close max (prepend u.orbit (by simp [Uses] : Uses Ω [])) Prf.hyp0.andE₁

#print axioms prepend
#print axioms item
#print axioms Tests.columns

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalRateAccount
