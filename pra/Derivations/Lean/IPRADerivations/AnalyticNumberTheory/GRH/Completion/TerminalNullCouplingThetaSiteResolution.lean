import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaRouteCoordinates
import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaNetworkResolution
import IPRADerivations.Algebra.FiniteSeries.ColumnPartners

/-! Copy the site frame over the b*m coordinates at each site.

The network only changes the site. Its target has the same remainder
as the source, so the copied Gram row is determined at site level. -/

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 7400

namespace LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta

open_ipra
open LeanProofs.IPRA.Algebra.FiniteSeries
open LeanProofs.IPRA.Algebra
open Primes (prime)
open Fermat (subst_prime)
open MinorSubst (volume subst_volume)
open LeanProofs.IPRA.Foundations.MasterCertificate (entry subst_entry)

variable {n : ℕ} {Γ : List (Fm PTm n)}

theorem gram_route_of_sites (p I R S Q b m T B e M Y W H : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (perm : Γ ⊢[PRAAx] siteMap T B Q)
    (frame : Γ ⊢[PRAAx] dualFrame p I R S Q M Y W H)
    (cols : Γ ⊢[PRAAx] columnPartners p I R S Q M Y e H T) :
    Γ ⊢[PRAAx] gramRoute p I R S Q b m T e
      (copyMatrix p I Q H (b*m) M) (copyWeights H (b*m) W) ((b*m)*H) := by
  unfold gramRoute
  ipra_enter [hu] with [hp,perm,frame,cols] using [subst_siteMap,subst_dualFrame,subst_columnPartners,
    subst_volume,subst_copyMatrix,subst_copyWeights]
  ipra_scope u sh Δ shifting [p,I,R,S,Q,b,m,T,B,e,M,Y,W,H]
  have coord := route_target_coordinates _ _ _ T' _ hu
  have size := mul_assoc (Γ := Δ) Q' b' m'
  have src := lt_congr (.eqRefl _) size hu
  have dst := lt_congr (.eqRefl _) size (gamma_partner_lt _ _ _ _ _ _ perm hu)
  have row := gram_row_of_columns _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp src dst coord.andE₁ coord.andE₂ frame cols
  ipra_rw [size.eqSymm] at row using [subst_gramRow]
  exact row

def sitePartners (p I R S Q M Y H E T r : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    columnPartners (Syn.shift p) (Syn.shift I) (Syn.shift R) (Syn.shift S) (Syn.shift Q)
      (Syn.shift M) (Syn.shift Y) (entry (Syn.shift E) (var 0)) (Syn.shift H) (entry (Syn.shift T) (var 0)))
ipra_subst sitePartners [subst_columnPartners,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem gram_routes_of_sites (p I R S Q b m E T B r M Y W H : PTm n)
    (hp : Γ ⊢[PRAAx] le one p) (perm : Γ ⊢[PRAAx] routes T B Q r)
    (frame : Γ ⊢[PRAAx] dualFrame p I R S Q M Y W H)
    (cols : Γ ⊢[PRAAx] sitePartners p I R S Q M Y H E T r) :
    Γ ⊢[PRAAx] gramRoutes p I R S Q b m E T r
      (copyMatrix p I Q H (b*m) M) (copyWeights H (b*m) W) ((b*m)*H) := by
  unfold gramRoutes
  unfold sitePartners at cols
  ipra_enter [hi] with [hp,perm,frame] using [subst_routes,subst_dualFrame,subst_copyMatrix,subst_copyWeights]
  exact gram_route_of_sites _ _ _ _ _ _ _ _ _ _ _ _ _ _ hp (route_at _ _ _ _ _ perm hi).andE₁ frame
    (cols.allOpen.wk.impE hi)

#print axioms gram_route_of_sites
#print axioms gram_routes_of_sites

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
