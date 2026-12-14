import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaPairAlgebra
import IPRADerivations.Algebra.FiniteSeries.GramResolution
import IPRADerivations.Algebra.FiniteSeries.MonomialUnit

/-! Scalar equations for the route of a Frobenius pairing.

Use the whole monic algebra. The defining polynomial need not be a
power of the generator, since the residue field may require an extension. -/

set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)
open HeckeColengthResidueSums (scalarVector subst_scalarVector)
open LeanProofs.IPRA.Foundations.MasterCertificate (sequence subst_sequence sequence_decode)

variable {n : ℕ} {Γ : List (Fm PTm n)}

def variableBody : PTm 2 :=
  let x := fstT (var 1)
  let y := sndT (var 1)
  packedVariable (fstT x) (sndT x) (fstT y) (sndT y) (var 0)

def variableTable (p I d L : PTm n) :=
  sequence variableBody L (pairT (pairT p I) (pairT d L))
ipra_subst variableTable [subst_sequence]

theorem variable_at (p I d L u : PTm n) (hu : Γ ⊢[PRAAx] lt u L) :
    Γ ⊢[PRAAx] entry (variableTable p I d L) u ≐ packedVariable p I d L u := by
  refine (sequence_decode variableBody hu).eqTrans ?_
  ipra_eval [variableBody,subst_packedVariable]

/-- The only matrix input for one edge. There is no dependence on
the degree of the jet or on its word addresses. -/
def gramRoute (p I R S Q b m T e M W H : PTm n) :=
  Fm.all (lt (var 0) (volume (Syn.shift Q) (Syn.shift b) (Syn.shift m)) ⟶
    gramRow (Syn.shift p) (Syn.shift I) (Syn.shift R) (Syn.shift S) (volume (Syn.shift Q) (Syn.shift b) (Syn.shift m))
      (Syn.shift M) (Syn.shift W) (Syn.shift e) (Syn.shift H) (var 0)
      (routedIndex (Syn.shift b * Syn.shift m) (Syn.shift T) (var 0)))
ipra_subst gramRoute [subst_gramRow,subst_routedIndex,subst_volume,Syn.subst_shift,Syn.shift_subst]

theorem gram_route_at (p I R S Q b m T e M W H u : PTm n)
    (route : Γ ⊢[PRAAx] gramRoute p I R S Q b m T e M W H)
    (hu : Γ ⊢[PRAAx] lt u (volume Q b m)) :
    Γ ⊢[PRAAx] gramRow p I R S (volume Q b m) M W e H u (routedIndex (b*m) T u) := by
  unfold gramRoute at route
  ipra_specialize route at u as row with [hu] using [subst_gramRow,subst_routedIndex,subst_volume]
  exact row

theorem resolved_variable (p I R S d Q b m T B e M W H u : PTm n)
    (hp : Γ ⊢[PRAAx] le two p) (hI : Γ ⊢[PRAAx] le one I) (hR : Γ ⊢[PRAAx] lt R (pw p I))
    (perm : Γ ⊢[PRAAx] siteMap T B Q)
    (route : Γ ⊢[PRAAx] gramRoute p I R S Q b m T e M W H)
    (hu : Γ ⊢[PRAAx] lt u (volume Q b m)) :
    let L := volume Q b m
    Γ ⊢[PRAAx] resolvedForm p I R S (wordLength d L) L M (variableTable p I d L) W e H u ≐
      packedVariable p I d L (routedIndex (b*m) T u) := by
  intro L
  have hv := gamma_partner_lt _ _ _ _ _ _ perm hu
  have row := gram_route_at _ _ _ _ _ _ _ _ _ _ _ _ _ route hu
  have full := packed_variable_unit p I R S d L (routedIndex (b*m) T u) hp hI hR
  refine (gram_resolution _ _ _ _ _ _ _ _ _ _ _ _ _ hp hI hR hv row).eqTrans ?_
  refine (jet_act_congr _ _ _ _ _ (.eqRefl _) ((variable_at p I d L _ hv).eqTrans full)).eqTrans ?_
  exact (jet_act_unit_monomial _ _ _ _ _ _ hp hI hR).eqTrans full.eqSymm

#print axioms variable_at
#print axioms gram_route_at
#print axioms resolved_variable

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
