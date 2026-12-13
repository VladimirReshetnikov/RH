import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalLatticeSampleCommon

/-! Assemble the determinant size estimate at any one mesh
covering the upper estimates, the chosen bound for the inverse
height, and any numerical probes of the exceptional primes. -/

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

def combinedGrid (J V : PTm 1) := grid a L r z b + advanceGrid a L b.filling J V

theorem sizes_of_frame (B : Budget) (M J V u i j l : PTm 1)
    (f : Γ ⊢[PRAAx] fieldInput a L r) (t : Γ ⊢[PRAAx] liveEntries a L r j l)
    (d : Γ ⊢[PRAAx] dimensions a r z)
    (hc : Γ ⊢[PRAAx] charges s h k) (hM : Γ ⊢[PRAAx] le one M)
    (pay : Γ ⊢[PRAAx] (localProducer s P τ h k r (fixed a L r) g w).affordable r B M z)
    (hu : Γ ⊢[PRAAx] le (grid a L r z b) u)
    (e : Γ ⊢[PRAAx] estimates a L r z b u)
    (c : Γ ⊢[PRAAx] frameChecks a L r b J V u i)
    (p : Γ ⊢[PRAAx] localCheck a L r s P τ h k g w u) :
    Γ ⊢[PRAAx] ((localProducer s P τ h k r (fixed a L r) g w).data r s B M).sizes r := by
  have v := ranks_on_grid a L r z b J V u i j l f t d e c
  have places := at_places a L r s P τ h k g w u v.andE₁ hc p
  let finite := localInput s P τ h k r (fixed a L r) g w
  exact fixed_sizes a L r z b u finite s B M v.andE₁ d hu e hM v.andE₂ pay places

theorem sizes_of_minor (B : Budget) (M J V u i j l W : PTm 1)
    (f : Γ ⊢[PRAAx] fieldInput a L r) (t : Γ ⊢[PRAAx] liveEntries a L r j l)
    (d : Γ ⊢[PRAAx] dimensions a r z)
    (hc : Γ ⊢[PRAAx] charges s h k) (hM : Γ ⊢[PRAAx] le one M)
    (pay : Γ ⊢[PRAAx] (localProducer s P τ h k r (fixed a L r) g w).affordable r B M z)
    (hu : Γ ⊢[PRAAx] le (combinedGrid a L r z b J V) u)
    (e : Γ ⊢[PRAAx] estimates a L r z b u)
    (hi : Γ ⊢[PRAAx] lt i a.degree)
    (minor : Γ ⊢[PRAAx] minorAt a L r u i W)
    (c : Γ ⊢[PRAAx] comparisonAt a L r b.filling J V u i)
    (p : Γ ⊢[PRAAx] localCheck a L r s P τ h k g w u) :
    Γ ⊢[PRAAx] ((localProducer s P τ h k r (fixed a L r) g w).data r s B M).sizes r := by
  have q := independent_of_minor a L r u i W minor
  exact sizes_of_frame a L r z b s P τ h k g w B M J V u i j l f t d hc hM pay
    (le_trans (le_add_right _ _) hu) e (.andI hi (.andI (le_trans (le_add_left _ _) hu) (.andI q c))) p

#print axioms sizes_of_frame
#print axioms sizes_of_minor

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalLatticeSample
