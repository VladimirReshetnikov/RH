import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSamplePlain
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalStableColumns

/-! Use the same observed coefficient table for the upper and
lower bounds. With sparse local probes this table also serves
for the finite primes. The vector and invariant lattice
tests add no mesh requirement. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 7100

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample

open_ipra
open LeanProofs.IPRA.Analysis
open TerminalTraceGram (Data)
open TerminalLatticeCyclic (normalized)
open TerminalGramProducer (Rates)
open TerminalLocalHeight (Budget)
open TerminalOriginalPrimeExponent (SourceData)

variable {Γ : List (Fm PTm 1)}

variable (a : Data 1) (L r : PTm 1) (z : Rates) (b : Margins)
variable (s : SourceData) (P τ h k : PTm 1) (g w : PTm 2)

def localCheck (u : PTm 1) :=
  vectors a L r s P τ h k g w ⋎
  (normalized a.generator a.degree ≐ a.generator ⋏
   le (probeCost s P τ h k r (fixed a L r) g w) u ⋏ sparse a L r s P τ h k g w u) ⋎
  TerminalStable.lattices s P τ h r g w a L k

theorem at_places (u : PTm 1) (ha : Γ ⊢[PRAAx] admissible a) (hc : Γ ⊢[PRAAx] charges s h k)
    (p : Γ ⊢[PRAAx] localCheck a L r s P τ h k g w u) :
    Γ ⊢[PRAAx] (localProducer s P τ h k r (fixed a L r) g w).localTests r s := by
  unfold localCheck at p
  ipra_cases p as [x,y] with [ha,hc]
  · exact vector_places _ _ _ _ _ _ _ _ _ _ ha hc x
  ipra_cases y as [sparseTest,lattice] with [ha,hc]
  · ipra_rcases sparseTest as ⟨f,t,e⟩
    exact sparse_places _ _ _ _ _ _ _ _ _ _ _ (.andI ha f) hc t e
  · exact TerminalStable.places _ _ _ _ _ _ _ _ _ _ ha hc lattice

def liveEntries (j l : PTm 1) :=
  (monus a.columns r ≐ zero ⋎ witness (polynomial L a.gamma) a.degree j) ⋏
  witness (polynomial L a.volume) a.degree l

def frameChecks (J V u i : PTm 1) :=
  lt i a.degree ⋏ le (advanceGrid a L b.filling J V) u ⋏
  independentAt a L r u i ⋏ comparisonAt a L r b.filling J V u i

theorem ranks_on_grid (J V u i j l : PTm 1)
    (f : Γ ⊢[PRAAx] fieldInput a L r) (t : Γ ⊢[PRAAx] liveEntries a L r j l)
    (d : Γ ⊢[PRAAx] dimensions a r z) (e : Γ ⊢[PRAAx] estimates a L r z b u)
    (c : Γ ⊢[PRAAx] frameChecks a L r b J V u i) :
    Γ ⊢[PRAAx] admissible a ⋏ (fixed a L r).full r := by
  unfold frameChecks at c
  ipra_rcases c as ⟨hi,hu,indep,p⟩
  unfold dimensions at d
  ipra_rcases d as ⟨hb,_,hx,hr,_⟩
  have low := floor_at_right a L r b.filling J V u i (source_of_field a L r f)
    hb hx hr e.andE₁ hi hu indep p
  exact ranks_of_floor a L r _ _ _ j l (.andI f (.andI low t))

#print axioms at_places
#print axioms ranks_on_grid

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
