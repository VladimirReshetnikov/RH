import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullPairColumns
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullEdgePrices

/-! Use the same incident data for prices and for the right factor of each test matrix. Only a singleton opposite row is read. -/

set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

/-- One place, including the data at all incident edges in a common order.
`raw` has the original directions as rows. `others` records opposite
singleton matrices. `counts` is the height multiplicity list. -/
structure Site (n : ℕ) where
  raw : PTm n
  mark : PTm n
  counts : PTm n
  others : PTm n
  marks : PTm n
  profiles : PTm n
  flags : PTm n
  exponents : PTm n
  edges : PTm n

namespace Site

variable (s t : Site n)

def reads (u e h' : PTm n) :=
  lt u s.edges ⋏ (entry s.exponents u ≐ e) ⋏ (entry s.marks u ≐ t.mark) ⋏
    (entry s.profiles u ≐ t.counts) ⋏ (h' ≐ one ⟶ entry s.others u ≐ t.raw)

def columns (p D m : PTm n) := rightFactor p D s.others s.flags s.exponents m s.edges

def tests (p D S m h : PTm n) := matrix p D S s.raw (s.columns p D m) h m s.edges

def fees (p J N h : PTm n) :=
  edgePrices p J s.mark s.counts s.marks s.profiles s.flags s.exponents h N s.edges

def basisAt (p D S m J N h : PTm n) :=
  frame p D S (s.tests p D S m h) h s.edges (s.fees p J N h)

def directions (p D S m J N h : PTm n) :=
  newRows p D S s.raw (s.columns p D m) h m s.edges (s.fees p J N h)

def cost (p D S m J N h i : PTm n) :=
  rowPrice p D S (s.tests p D S m h) h s.edges (s.fees p J N h) i

def vanishes (p D S m J N h i u : PTm n) :=
  pairingNull p D S (s.tests p D S m h) h s.edges (s.fees p J N h) i u

theorem source_fee (p J N h h' u e : PTm n)
    (read : Γ ⊢[PRAAx] s.reads t u e h') (src : Γ ⊢[PRAAx] entry s.flags u ≐ zero) :
    Γ ⊢[PRAAx] entry (s.fees p J N h) u ≐ sourceBlock p J e s.mark t.mark s.counts t.counts N h := by
  unfold reads at read
  ipra_rcases read as ⟨hu,he,hm,hk,_⟩
  exact source_prices_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu he hm hk src

theorem partner_fee (p J N h h' u e : PTm n)
    (read : Γ ⊢[PRAAx] s.reads t u e h') (dst : Γ ⊢[PRAAx] neg (entry s.flags u ≐ zero)) :
    Γ ⊢[PRAAx] entry (s.fees p J N h) u ≐ partnerBlock p J e t.mark s.mark t.counts s.counts N h := by
  unfold reads at read
  ipra_rcases read as ⟨hu,he,hm,hk,_⟩
  exact partner_prices_at _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hu he hm hk dst

theorem vanish_dot (p D S m J N h i u : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hD : Γ ⊢[PRAAx] le one D)
    (hi : Γ ⊢[PRAAx] lt i h) (hu : Γ ⊢[PRAAx] lt u s.edges)
    (z : Γ ⊢[PRAAx] s.vanishes p D S m J N h i u) :
    Γ ⊢[PRAAx] fieldDot p D S (s.directions p D S m J N h) (s.columns p D m) m i u ≐ zero :=
  changed_zero p D S s.raw _ h m _ _ i u hp hD hi hu z

end Site

#print axioms Site.source_fee
#print axioms Site.partner_fee
#print axioms Site.vanish_dot

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
