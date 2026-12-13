import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleOrbitPlan

/-! The requested sample already has the layout, complete grid and literal estimates. Its remaining conjugacy tests run over the original scalar prefix. -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample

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

variable {Γ : List (Fm PTm 1)}

variable {s : Inputs} {t : PTm 1} (p : OrbitSample s t)

theorem caps_ready
    (hl : Γ ⊢[PRAAx] lt p.l (tableSize p.S)) (ht : Γ ⊢[PRAAx] le one (length (familyAt p.S p.q p.l)))
    (hv : Γ ⊢[PRAAx] le one p.a.columns) (hg : Γ ⊢[PRAAx] le one p.a.group)
    (sq : Γ ⊢[PRAAx] shape p.Q p.a.columns p.R) (iso : Γ ⊢[PRAAx] coisometry p.Q p.a.columns p.R)
    (h : Γ ⊢[PRAAx] primaryChecks p.data p.L p.r p.rates p.margins p.S p.q p.l p.u) :
    Γ ⊢[PRAAx] sampleCaps p.data p.L p.r p.rates p.margins p.u := by
  have full := classes_project p.diagram p.deg p.a.classes p.Q p.a.columns (search_of_entry p.S p.q p.l hl ht)
    hv sq (rank_of_coisometry p.Q p.a.columns p.R sq iso)
  have f := (SpreadGreedyStack.fields (Γ := Γ) p.j₀ p.d p.a.columns p.m p.request).andE₂.andE₂
  have e := boundary s cutoffCoordinate t p.M p.T p.a.columns p.m p.y f.andE₁ f.andE₂
  let raw := fun C => stack (ambient backReader C) p.labels p.a.classes p.m p.y
  exact caps_of_primary p.a p.L₀ p.r p.rates p.b p.S p.q p.l p.u p.Y p.projected (width p.labels p.m)
    (raw p.P) (raw p.second) hl ht hg e full h

variable {Ω : Set (Fm PTm 1)}

def partners (Ω : Set (Fm PTm 1)) : Prop :=
  ∀ j : PTm 1, lt j (length p.L₀) ∈ Ω →
    ∃ k : PTm 1, lt k (succ (fstT p.W)) ∈ Ω ∧
      distanceBounded (point (evaluation p.W p.a.degree p.i k)) (evaluation p.W p.a.degree p.i j) one p.den ∈ Ω

theorem raw_ready (max : Maximal Consistent Ω)
    (hl : lt p.l (tableSize p.S) ∈ Ω) (ht : le one (length (familyAt p.S p.q p.l)) ∈ Ω)
    (hv : le one p.a.columns ∈ Ω) (hg : le one p.a.group ∈ Ω) (hi : lt p.i p.a.degree ∈ Ω)
    (sq : shape p.Q p.a.columns p.R ∈ Ω) (iso : coisometry p.Q p.a.columns p.R ∈ Ω)
    (field : fieldInput p.data p.L p.r ∈ Ω) (h : p.partners Ω) :
    rawComparison p.data p.L p.r p.margins one p.V p.u p.i ∈ Ω := by
  have empty : Uses Ω [] := by simp [Uses]
  have rank : TerminalEulerRank.test p.a.generator p.a.degree ∈ Ω :=
    close max (Γ := [fieldInput p.data p.L p.r]) (by simp [Uses,field])
      (source_of_field p.data p.L p.r Prf.hyp0).andE₂.andE₂
  have hden : le one p.den ∈ Ω :=
    close max empty (paired_positive p.B p.a.group p.a.support p.prec
      (le_trans (Common.one_le_succ _) (le_add_right _ _)))
  have layout := packed_layout (Γ := []) p.j₀ p.d p.a.columns p.R p.m p.Q p.key p.payload
  exact raw_of_partners max s cutoffCoordinate t p.M p.P frontReader precisionReader backReader frontReader
    p.inner p.j₀ p.d p.m p.request p.a p.L₀ p.b p.S p.q p.l p.Q p.B p.V p.u p.i hl ht hv hg hi sq iso
    (close max empty layout.andE₁)
    (close max empty (front_at p.j₀ p.d p.R p.m p.key p.payload)) (close max empty p.read_precision)
    (partners_of_prefix max p.a.generator p.a.degree p.L₀ p.N p.u p.i one p.den hi rank hden h)

#print axioms caps_ready
#print axioms raw_ready

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample.OrbitSample
