import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleBase
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleLayout
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleCode

/-! Use one record per site to compute the word length bound, common degree, directions and factor table. The network cost uses the original unshifted coupling parameter. -/

set_option autoImplicit false
set_option maxHeartbeats 1640000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)
open TerminalSourceFamilyTable (horizon)

variable {n : ℕ} {Γ : List (Fm PTm n)}

structure FamilyNetwork (n : ℕ) where
  records : PTm n
  p : PTm n
  J : PTm n
  S : PTm n
  m : PTm n
  N : PTm n
  r : PTm n
  Q : PTm n
  marks : PTm n
  counts : PTm n
  forward : PTm n
  inverse : PTm n
  edges : PTm n

namespace FamilyNetwork

variable (a : FamilyNetwork n)

def family (s : PTm n) := tupleFamily a.records s
def base := tupleBase a.records a.Q
def words := pw a.base a.Q
def spacing := tupleWidth a.records a.m a.N a.Q
def degree := pw a.p a.J * pw (pw a.p a.spacing) a.Q
def directions := radixNetwork a.p a.J a.spacing (tupleRadices a.records a.Q) a.degree a.m a.N a.Q

def factors (H : PTm n) :=
  tupleRows a.p a.degree a.S H a.m a.J a.directions a.marks a.counts a.forward a.inverse a.edges
    a.N a.r a.Q a.base a.records

def permutation := routes a.forward a.inverse a.Q a.r
def limited := boundedEdges a.edges a.J a.r
def cost := networkCosts a.p a.degree a.S a.m a.J a.directions a.marks a.counts
  a.forward a.inverse a.edges a.N a.r a.Q
def fees := directedFees a.p a.J a.marks a.counts a.forward a.inverse a.edges a.N a.r a.Q

def shift (D I d w : PTm n) := shiftPrice a.p a.J D I d w a.cost

theorem positive (hp : Γ ⊢[PRAAx] prime a.p) : Γ ⊢[PRAAx] le one a.degree := by
  have pos := le_trans Common.one_le_two hp.andE₁
  exact Common.one_le_mul _ _ (pw_one_le pos _) (pw_one_le (pw_one_le pos _) _)

theorem price (hp : Γ ⊢[PRAAx] prime a.p)
    (perm : Γ ⊢[PRAAx] a.permutation) (limited : Γ ⊢[PRAAx] a.limited) :
    Γ ⊢[PRAAx] le a.cost a.fees :=
  network_bound _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp (a.positive hp) perm limited

theorem site_capacity_bounds (s : PTm n) (hp : Γ ⊢[PRAAx] prime a.p) (hs : Γ ⊢[PRAAx] lt s a.Q)
    (hm : Γ ⊢[PRAAx] le (a.family s).rank a.m) (hN : Γ ⊢[PRAAx] le (horizon (a.family s).shape) a.N) :
    let f := a.family s
    Γ ⊢[PRAAx] f.fitsDigit a.p a.spacing ⋏ f.siteRectangle a.p a.degree a.J a.spacing a.directions s := by
  intro f
  have hb := tuple_radix_at a.records a.Q s hs
  exact .andI (f.fits_radix_width _ _ _ _ _ _ _ hp hs (tuple_extent_at _ _ _ hs) hb hm hN)
    (f.radix_site_rectangle _ _ _ _ _ _ _ _ _ hs hb hm hN)

end FamilyNetwork

#print axioms FamilyNetwork.positive
#print axioms FamilyNetwork.price
#print axioms FamilyNetwork.site_capacity_bounds

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame
