import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSite

/-! If one pairing column vanishes opposite a singleton, the Frobenius pairing of the actual transformed directions vanishes. The two implications share the same conclusion. -/

set_option autoImplicit false
set_option maxHeartbeats 1680000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def Site.paired (s t : Site n) (p D S m J N e h h' i j : PTm n) :=
  pairing p D e (s.directions p D S m J N h) (t.directions p D S m J N h') i j m ≐ zero

variable (s t : Site n) (p D S m J N e h h' i j u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h')
include hp hD hi hj

theorem Site.source_zero (read : Γ ⊢[PRAAx] s.reads t u e h')
    (src : Γ ⊢[PRAAx] entry s.flags u ≐ zero)
    (z : Γ ⊢[PRAAx] s.vanishes p D S m J N h i u ⋏ h' ≐ one) :
    Γ ⊢[PRAAx] s.paired t p D S m J N e h h' i j := by
  unfold Site.reads at read
  ipra_rcases read as ⟨hu,he,_,_,other⟩
  let X := s.directions p D S m J N h
  let g := t.basisAt p D S m J N h'
  have steps := source_terms p D S e X t.raw g h' m i j s.others s.flags s.exponents s.edges u
    hp hD hj z.andE₂ hu (other.impE z.andE₂) he src
  exact transfer_zero p D S e X _ i j X _ i u _ e m hp hD steps
    (s.vanish_dot p D S m J N h i u hp hD hi hu z.andE₁)

theorem Site.partner_zero (read : Γ ⊢[PRAAx] t.reads s u e h)
    (dst : Γ ⊢[PRAAx] neg (entry t.flags u ≐ zero))
    (z : Γ ⊢[PRAAx] t.vanishes p D S m J N h' j u ⋏ h ≐ one) :
    Γ ⊢[PRAAx] s.paired t p D S m J N e h h' i j := by
  unfold Site.reads at read
  ipra_rcases read as ⟨hu,he,_,_,other⟩
  let Y := t.directions p D S m J N h'
  let g := s.basisAt p D S m J N h
  have steps := partner_terms p D S e Y s.raw g h m j i t.others t.flags t.exponents t.edges u
    hp hD hi z.andE₂ hu (other.impE z.andE₂) he dst
  exact transfer_zero p D S e _ Y i j Y _ j u _ zero m hp hD steps
    (t.vanish_dot p D S m J N h' j u hp hD hj hu z.andE₁)

#print axioms Site.source_zero
#print axioms Site.partner_zero

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
