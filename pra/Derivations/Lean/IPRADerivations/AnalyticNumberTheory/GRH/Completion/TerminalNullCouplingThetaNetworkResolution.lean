import IPRADerivations.AnalyticNumberTheory.GRH.Completion.TerminalNullCouplingThetaGapResolution

/-! Resolve all weighted forms against the same network in the parameter quotient.

One matrix M and one multiplicity table W serve every edge and every
Frobenius power. The scalar equations contain no series or truncation. -/

set_option autoImplicit false
set_option maxHeartbeats 1100000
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

variable {n : ℕ} {Γ : List (Fm PTm n)}

def gramRoutes (p I R S Q b m E T r M W H : PTm n) :=
  Fm.all (lt (var 0) (Syn.shift r) ⟶
    gramRoute (Syn.shift p) (Syn.shift I) (Syn.shift R) (Syn.shift S)
      (Syn.shift Q) (Syn.shift b) (Syn.shift m) (entry (Syn.shift T) (var 0))
      (entry (Syn.shift E) (var 0)) (Syn.shift M) (Syn.shift W) (Syn.shift H))
ipra_subst gramRoutes [subst_gramRoute,subst_entry,Syn.subst_shift,Syn.shift_subst]

theorem gram_routes_at (p I R S Q b m E T r M W H i : PTm n)
    (res : Γ ⊢[PRAAx] gramRoutes p I R S Q b m E T r M W H) (hi : Γ ⊢[PRAAx] lt i r) :
    Γ ⊢[PRAAx] gramRoute p I R S Q b m (entry T i) (entry E i) M W H := by
  unfold gramRoutes at res
  ipra_specialize res at i as row with [hi] using [subst_gramRoute,subst_entry]
  exact row

theorem resolution_row (p I R S d Q b m E T B Λ r M W H j : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le one I) (hR : Γ ⊢[PRAAx] lt R (pw p I))
    (perm : Γ ⊢[PRAAx] routes T B Q r)
    (res : Γ ⊢[PRAAx] gramRoutes p I R S Q b m E T r M W H) :
    let L := volume Q b m
    let N := wordLength d L
    let x := FiniteSeries.familyData p I R S N L M (variableTable p I d L) E Λ r d
    Γ ⊢[PRAAx] weightedSum formRowBody p I N H W (pairT j x) ≐
      projectedRow p d Q b m E T Λ I r j := by
  intro L N x
  refine gap_row_exchange projectedEdgeBody p I R S N L M (variableTable p I d L) E Λ r d W H j
    (pairT j (xiWordData p d Q b m E T Λ p I r)) hp hI hR ?_
  unfold N L
  ipra_enter [hi] with [hp,hI,hR,perm,res] using [subst_prime,pw,subst_routes,subst_gramRoutes,
    subst_wordLength,subst_volume,subst_variableTable,subst_xiWordData]
  ipra_scope i sh Δ shifting [p,I,R,S,d,Q,b,m,E,T,B,Λ,r,M,W,H,j]
  have edge := gram_routes_at p' I' R' S' Q' b' m' E' T' r' M' W' H' i res hi
  have eq := gap_resolution p' I' R' S' d' Q' b' m' (entry T' i) (entry B' i) (entry E' i)
    M' W' H' j' (entry (entry Λ' i) j') hp hI hR (route_at _ _ _ _ _ perm hi).andE₁ edge
  exact eq.eqTrans (projected_edge_at p' d' Q' b' m' E' T' Λ' I' r' j' i).eqSymm

theorem network_resolution (p I R S d Q b m E T B Λ r M W H : PTm n)
    (hp : Γ ⊢[PRAAx] prime p) (hI : Γ ⊢[PRAAx] le one I) (hR : Γ ⊢[PRAAx] lt R (pw p I))
    (perm : Γ ⊢[PRAAx] routes T B Q r)
    (res : Γ ⊢[PRAAx] gramRoutes p I R S Q b m E T r M W H) :
    let L := volume Q b m
    Γ ⊢[PRAAx] gapFamily p I R S (wordLength d L) L M (variableTable p I d L) E Λ r d W H ≐
      projectedCoupling p d Q b m E T Λ I r := by
  intro L
  refine gap_family_exchange projectedPowerBody p I R S (wordLength d L) L M (variableTable p I d L)
    E Λ r d W H (xiWordData p d Q b m E T Λ p I r)
    (le_trans Common.one_le_two hp.andE₁) ?_
  unfold L
  ipra_enter [_hj] with [hp,hI,hR,perm,res] using [subst_prime,pw,subst_routes,subst_gramRoutes,
    subst_wordLength,subst_volume,subst_variableTable,subst_xiWordData]
  ipra_scope j sh Δ shifting [p,I,R,S,d,Q,b,m,E,T,B,Λ,r,M,W,H]
  exact (resolution_row p' I' R' S' d' Q' b' m' E' T' B' Λ' r' M' W' H' j hp hI hR perm res).eqTrans
    (projected_power_at p' d' Q' b' m' E' T' Λ' I' r' j).eqSymm

#print axioms gram_routes_at
#print axioms resolution_row
#print axioms network_resolution

end LeanProofs.IPRA.AnalyticNumberTheory.GRH.TerminalNullFrame.LiftSubst.Theta
