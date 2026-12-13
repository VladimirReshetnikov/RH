import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullMarkingRetained
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullTupleRealization

/-! Specialize the signed expansion to the very directions used for
Schur detection. Each site uses its own power of the generator. -/

set_option autoImplicit false
set_option maxHeartbeats 2310000
set_option maxRecDepth 7000

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork

open_ipra
open LeanProofs.IPRA.Analysis
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open LeanProofs.IPRA.Foundations.SequenceComposition (entry_congr)
open HeckeColengthResidueSums (weightedVector subst_weightedVector weighted_vector_at coordinateBody coordinate_body_at)
open Primes (prime)

variable {n : ℕ} {Γ : List (Fm PTm n)}

variable (a : FamilyNetwork n)

def localWeights (H s i : PTm n) :=
  basisWeights (pw a.p (succ H)) (a.family s).basisChange i (a.family s).size

def retainedAt (H s i : PTm n) :=
  retainedVector (a.family s) (pw a.p (succ H)) a.degree (siteWeight a.p a.J a.spacing s) i

def expansionAt (H s i : PTm n) :=
  let f := a.family s
  let W := replayTable a.p a.degree a.S H a.m a.J a.directions a.marks a.counts
    a.forward a.inverse a.edges a.N a.r s
  transportSum a.p a.degree a.S H W (a.localWeights H s i) f.diagram f.marking f.fibres f.count f.size

theorem site_change (H s i : PTm n) (hp : Γ ⊢[PRAAx] prime a.p) (hs : Γ ⊢[PRAAx] lt s a.Q)
    (valid : Γ ⊢[PRAAx] (a.family s).valid) (hm : Γ ⊢[PRAAx] le (a.family s).rank a.m)
    (hn : Γ ⊢[PRAAx] le (TerminalSourceFamilyTable.horizon (a.family s).shape) a.N)
    (hi : Γ ⊢[PRAAx] lt i (a.family s).retained)
    (eq : Γ ⊢[PRAAx] retainedRow (a.family s) (pw a.p (succ H)) i) :
    Γ ⊢[PRAAx] a.retainedAt H s i ≐ a.expansionAt H s i := by
  let f := a.family s
  have b := a.site_capacity_bounds s hp hs hm hn
  have room := (f.digit_capacity a.p a.degree a.J a.spacing a.Q s hp hs (le_refl _) b.andE₁).andE₁
  refine (retained_evaluation f a.p a.degree a.S H (siteShift a.J a.spacing s) i hp room hi eq).eqTrans ?_
  exact f.site_transport a.p a.degree a.S H a.m a.J a.spacing a.directions a.marks a.counts
    a.forward a.inverse a.edges a.N a.r a.Q s hp valid hm hn hs (le_refl _) b.andE₁ b.andE₂
    (a.localWeights H s i)

#print axioms site_change

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.FamilyNetwork
