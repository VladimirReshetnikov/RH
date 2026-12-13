import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullSitePairing

/-! The finite-field alternative for an incident edge. In the underpaid case the Frobenius pairing itself is zero. No vanishing tests occur in the hypotheses. -/

set_option autoImplicit false
set_option maxHeartbeats 990000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (s t : Site n) (p D S m J N e h h' i j u v I R : PTm n)

def Site.pays (s t : Site n) (p D S m J N e h h' i j I R : PTm n) :=
  paid p J e s.mark t.mark I R h h' (s.cost p D S m J N h i) (t.cost p D S m J N h' j)

/-- A single basis per site and height works at every matching edge. -/
theorem Site.paid_or_zero
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D) (he : Γ ⊢[PRAAx] le e J)
    (hr : Γ ⊢[PRAAx] le (pw p J) R) (hi : Γ ⊢[PRAAx] lt i h) (hj : Γ ⊢[PRAAx] lt j h')
    (a : Γ ⊢[PRAAx] s.reads t u e h') (b : Γ ⊢[PRAAx] t.reads s v e h)
    (src : Γ ⊢[PRAAx] entry s.flags u ≐ zero) (dst : Γ ⊢[PRAAx] neg (entry t.flags v ≐ zero)) :
    Γ ⊢[PRAAx] s.pays t p D S m J N e h h' i j I R ⋎ s.paired t p D S m J N e h h' i j := by
  have edge := paid_or_pairing p D S J e s.mark t.mark s.counts t.counts N I R
    (s.tests p D S m h) h s.edges (s.fees p J N h) i u
    (t.tests p D S m h') h' t.edges (t.fees p J N h') j v hp hD he hr hi a.andE₁ hj b.andE₁
    (s.source_fee t p J N h h' u e a src) (t.partner_fee s p J N h' h v e b dst)
  ipra_rcases edge as pay | right | left with [hp,hD,hi,hj,a,b,src,dst]
  · exact .orI₁ pay
  · exact .orI₂ (s.partner_zero t p D S m J N e h h' i j v hp hD hi hj b dst right)
  · exact .orI₂ (s.source_zero t p D S m J N e h h' i j u hp hD hi hj a src left)

theorem Site.basis_unit (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] unimodular (packet p D S) (tensor p D) (s.basisAt p D S m J N h) h :=
  (common_frame p D S (formTable (packet p D S) (s.tests p D S m h) h s.edges)
    h s.edges (s.fees p J N h) hp hD hh).andE₁

theorem Site.basis_cost (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hh : Γ ⊢[PRAAx] le one h) :
    Γ ⊢[PRAAx] weight (commonCosts p D S (formTable (packet p D S) (s.tests p D S m h) h s.edges)
      h s.edges (s.fees p J N h)) h ≐ blockWeight h (s.fees p J N h) s.edges :=
  (common_frame p D S (formTable (packet p D S) (s.tests p D S m h) h s.edges)
    h s.edges (s.fees p J N h) hp hD hh).andE₂

#print axioms Site.paid_or_zero
#print axioms Site.basis_unit
#print axioms Site.basis_cost

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
